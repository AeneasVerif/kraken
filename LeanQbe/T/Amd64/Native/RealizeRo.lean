/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Mix.RoLink
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Amd64.Native.ByteSemRo
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
import LeanQbe.T.Logic.MemLemmas

/-!
# x86-64 SLRO `.rodata` + `CallTable` + Open-Extern Realization (`LeanQbe.T.Amd64.Native.RealizeRo`)

Strictly arch-isolated x86-64 realization layer (`0` Arm64 imports, `0` `@[extern]`/`unsafe`,
`<= std3`, `0` diff on `LeanQbe/Claims/*`) lifting `LinkedCertTablesRo` certificates (with
non-empty `.rodata`, `.callTable` trampolines, `.stackalloc`, and open external callees `ext₀`)
onto the closed host-free NX byte-fetching semantics `Amd64.Native.byteSemRo : RoNativeSem`:

* `x64PostPairOkTablesRo`: `PostPairOkTablesRo x64Target` instance from
  `x64_postPair_lowerFn_tables_ro_correct`.
* `x64_tablesOk_of_roBuild`: discharges `x64Target.TablesOk` on `x64RoHostOfBuild {}` hosts.
* `realizeRoOpen`: open SLRO realization allowing `ext₀` external native callees embedded in `code`
  alongside `cert.code`.
* `realizeRo`: closed (`ext₀ = []`) SLRO realization from `LinkedCertTablesRo` +
  `assembleX64RoCodeImage {}` onto `Amd64.Native.byteSemRo`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Mix LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge

/-! ## 1. `PostPairOkTablesRo x64Target` & `TablesOk` on `x64RoHostOfBuild` -/

/-- `x64Target` satisfies `PostPairOkTablesRo` via `x64_postPair_lowerFn_tables_ro_correct`. -/
public instance x64PostPairOkTablesRo : PostPairOkTablesRo x64Target where
  label_mem := PostPairOk.label_mem (T := x64Target)
  lowerFn_tables_ro_correct := x64_postPair_lowerFn_tables_ro_correct

/-- `x64Target` satisfies unified `PostPairOkGen` via `x64_postPair_lowerFn_gen_correct`. -/
public instance x64PostPairOkGen : PostPairOkGen x64Target where
  label_mem := PostPairOk.label_mem (T := x64Target)
  lowerFn_gen_correct := x64_postPair_lowerFn_gen_correct

private theorem x64_emitTables_infix_of_flatMap :
    ∀ {tables : List CallTable} {prog : _root_.Program} {k₀ : Nat},
      (emitTables x64Target.toIsa tables).IsInfixAt prog k₀ →
      ∀ tbl ∈ tables, ∃ k : Nat, (x64EmitTable tbl).IsInfixAt prog k
  | [], _, _, _, _, hm => nomatch hm
  | t₀ :: ts, prog, k₀, hinf, tbl, hm => by
    rcases hinf with ⟨rest, hrest⟩
    dsimp only [emitTables] at hrest
    rw [List.flatMap_cons, List.append_assoc] at hrest
    rcases List.mem_cons.mp hm with rfl | hts
    · exact ⟨k₀, _, hrest⟩
    · refine x64_emitTables_infix_of_flatMap
        (k₀ := k₀ + (x64Target.frame.emitTable t₀).length) ?_ tbl hts
      refine ⟨rest, ?_⟩
      dsimp only [emitTables]
      rw [← List.drop_drop, ← hrest, List.drop_left]

/-- Discharge `x64Target.TablesOk` on any `x64RoHostOfBuild {}` host when `emitTables` is an infix
of `code` and every table target symbol is non-empty. -/
public theorem x64_tablesOk_of_roBuild (globals : List String) (code : _root_.Program)
    (ds : List RodataDef) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage {} globals code ds = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {tables : List CallTable} {k₀ : Nat}
    (hinf : (emitTables x64Target.toIsa tables).IsInfixAt code k₀)
    (hne : ∀ tbl ∈ tables, ∀ f ∈ tbl.targets, f.isEmpty = false) :
    x64Target.TablesOk (x64RoHostOfBuild {} globals code ds img hbuild baseAddr) tables := by
  let roDirs := (assembleX64RoCodeImage_spec {} globals code ds img hbuild).choose
  have h1 := (assembleX64RoCodeImage_spec {} globals code ds img hbuild).choose_spec
  let imgFull := h1.choose
  have h2 := h1.choose_spec
  rcases h2 with ⟨_, ha, htxtEq, _, _, _, _, _, _, _, _⟩
  have hfitFull : baseAddr.toUInt64.toNat + imgFull.text.size < 2 ^ 64 := htxtEq ▸ hfit
  obtain ⟨hprog, hlay, hloadFull⟩ :=
    x64V2HostOfBuild_loaded {} (globals ++ img.roEntries.map (·.1)) (code ++ roDirs) imgFull ha
      baseAddr hfitFull
  refine x64_tablesOk_of_pinned_v2Layout hprog hlay hloadFull.labels_unique
    (fun _ _ _ _ => rfl) fun tbl htbl => ⟨hne tbl htbl, ?_⟩
  obtain ⟨k, rest, hrest⟩ := x64_emitTables_infix_of_flatMap hinf tbl htbl
  refine ⟨k, rest ++ roDirs, ?_⟩
  have hle : k ≤ code.length := by
    have hlen := congrArg List.length hrest
    simp only [List.length_append, List.length_drop, x64EmitTable, List.length_cons] at hlen
    omega
  rw [List.drop_append_of_le_length hle, ← hrest, List.append_assoc]

/-! ## 2. Host-Free `byteSemRo` Spec Lifting with `ArenaNoWrap` -/

/-- Lift per-base `x64Target.FnSpecRo` (with `ArenaNoWrap` threaded from `ConformingCall`) onto
the host-free NX `Amd64.Native.byteSemRo` specification. -/
public theorem x64_spec_byteSemRo_of_fnSpecRo_noWrap
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat} {code roDirs : _root_.Program}
    {hostOf : Int64 → _root_.Host}
    (harch : img.arch = .x86_64)
    (hcr : img.codeSize ≤ img.rodataOff) (hrt : img.rodataOff ≤ img.text.size)
    (hsz63 : img.text.size < 2 ^ 63)
    (hbound : bound ≤ maxNativeStack)
    (hscr : abi.scratchWellFormed = true)
    (hno : noBareRelLabelProg code = true)
    (hdata : isDataOnlyProg roDirs = true)
    (hconfEx : X64HostConfExRo img entry abi domOk maxNativeStack)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      h.prog = code ++ roDirs ∧
      Kraken.Executable.sizeBefore (@Host.exe h) code.length = img.codeSize ∧
      X64V2CodeLoaded XedKrakenDecodeRel img.toCodeImage baseAddr h ∧
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        x64Target.FnSpecRo h (img.roStateAt baseAddr) entry spec bound nX ∧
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
  obtain ⟨hprog, hcodeEnd, hload, spec, hfn, hcallSpec⟩ := hspecFn baseAddr halign hfit
  obtain ⟨m, harena, hmEq0⟩ := BenchmarkCertKit.sep_extract_eq hconf.mem_sep
  have hmemEq : (x64Machine.abi.T.mach.mem s =⋆
      Eq m ⋆ x64Machine.abi.T.Entry (x64Machine.abi.T.mach.getGpr s x64Machine.abi.T.frame.sp)
        (x64Machine.toAddr ra) bound ⋆ (Eq (img.roMemAt baseAddr) ⋆ R)) :=
    sep_mono_mid (fun _ he => x64Machine.abi.entry_of_entryFrame he) hmEq0
  have hdisjRoM : (img.roMemAt baseAddr).inter m = ∅ := by
    have hrot : ((Eq (img.roMemAt baseAddr) ⋆ Eq m) ⋆
        (x64Machine.abi.T.Entry (x64Machine.abi.T.mach.getGpr s x64Machine.abi.T.frame.sp)
          (x64Machine.toAddr ra) bound ⋆ R)) (x64Machine.abi.T.mach.mem s) :=
      sep_cast hmemEq (by ac_rfl)
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hrot
    obtain ⟨_, _, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm1
    exact hdisj
  have ⟨hraReg, hspEntry⟩ := x64Machine.abi.raReg_spEntry_of_stackPre hconf.stack_pre
  have hspSpec := hcallSpec ins hdom inBufs scrBufs hconf.matches_inputs hconf.matches_scratch
    hconf.no_wrap_in hconf.no_wrap_scr m harena hdisjRoM
  have hevHost := hfn (nativeArgs inBufs scrBufs abi.args.toList) m _ _ hspSpec s
    (x64Machine.toAddr ra) R (hconf.argsIn_nativeArgs hscr) hraReg hspEntry hmemEq
  have hlbl := (hload.entry_label_eq hent).1
  have hevHost' : Eventually (step1 (@Host.exe (hostOf baseAddr)))
      (ReturnPost x64Machine s ra bound (Eq (img.roMemAt baseAddr) ⋆ R) scrBufs abi.outs (Q ins))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
    change Eventually (x64Target.mach.step (hostOf baseAddr)) _
      (x64Target.mach.mkState s (x64Machine.toAddr (baseAddr + Int64.ofNat off)))
    rw [← hlbl]
    refine eventually_weaken _ _ _ _ (fun st hst => ?_) hevHost
    rcases hst with ⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨outs, houts, hq⟩, hretsIn, hrest, hmemOut⟩ |
      ⟨_, _, _, _, hfalse, _⟩
    · have hrc := x64Machine.abi.retGpr_eq_of_retsIn hretsIn
      have houtsBig : ArenaReadsOuts (x64Machine.abi.T.mach.mem (x64Machine.abi.T.mach.data st))
          scrBufs abi.outs outs :=
        houts.mono_sep (sep_cast hmemOut
          (sep_assoc (Eq m')
            (x64Machine.abi.T.Exit (x64Machine.abi.T.mach.getGpr s x64Machine.abi.T.frame.sp) bound)
            (Eq (img.roStateAt baseAddr).mem ⋆ R)))
      exact ⟨hpc, x64Machine.abi.calleeSavedOk_of_restored hrest,
        x64Machine.abi.spRestored_of_restored hrest, ⟨outs, houtsBig, hrc ▸ hq⟩,
        m', sep_mono_mid (fun _ hex => x64Machine.abi.exitFrame_of_exit hex) hmemOut⟩
    · exact False.elim hfalse
  exact eventually_byteStep1Ro_of_host hprog hcodeEnd (Nat.le_trans hcr hrt) hload hno hdata
    hconf.ra_outside (fun _ hr => hr.1) hevHost'

/-! ## 3. Open & Closed x86-64 `RealizationRo byteSemRo U` Builders -/

/-- **Open x86-64 SLRO `RealizationRo` builder** targeting `Amd64.Native.byteSemRo`:
lifts a `LinkedCertTablesRo` (supporting `.rodata`, `.callTable`, `.stackalloc`, and non-empty
external native callees `ext₀` embedded in `code` alongside `cert.code`) to a host-free NX
`RealizationRo byteSemRo U`. -/
@[expose] public def realizeRoOpen (U : QbeUnitRo) {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo x64Target U.mod tables ext₀ [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (code : _root_.Program) (k₀ : Nat) (hk₀ : k₀ ≤ code.length)
    (hinf : cert.code.IsInfixAt code k₀)
    (exports : List Sym) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage {} exports code U.mod.rodata = .ok img)
    (hroConf : RoImgConforms img U.mod)
    (_habi : abiClean code = true)
    (hnoRel : noBareRelLabelProg code = true)
    (htblNe : ∀ tbl ∈ tables, ∀ f ∈ tbl.targets, f.isEmpty = false)
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ ext₀, p.1.1 ∉ U.mod.fns.map Fn.name))
    (hext : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} exports code U.mod.rodata img hbuild baseAddr
      ∀ p ∈ ext₀,
        x64Target.FnSpecRo h (img.roStateAt baseAddr) p.1.1
          (U.bodyEnv (img.roStateAt baseAddr) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) :
    RealizationRo byteSemRo U where
  image := img
  exports := exports
  lift := by
    intro fn abi dom post hfn hspec
    have hsp := assembleX64RoCodeImage_spec {} exports code U.mod.rodata img hbuild
    let roDirs := hsp.choose
    have h1 := hsp.choose_spec
    have h2 := h1.choose_spec
    rcases h2 with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, hnx⟩
    have hok := RoImageOk.of_nxValid hnx
    have hentEx := hok.entry_ok fn hfn
    have hconfBase := x64_conformingCallRo_of_dom (abi := abi) (maxBytes := maxNativeArenaBytes)
      hcr hrt hsz63 hentEx (Nat.le_refl _)
    have hconfEx : X64HostConfExRo img fn abi dom maxNativeStack :=
      fun ins hdom => hconfBase ins (hspec.arenaDom_of_dom hdom)
    have hspec0 := hspec
    obtain ⟨body, hmemFn, hsw, _, _⟩ := hspec
    refine x64_spec_byteSemRo_of_fnSpecRo_noWrap
      (bound := cert.bound fn) (nX := nX) (code := code) (roDirs := roDirs)
      (hostOf := x64RoHostOfBuild {} exports code U.mod.rodata img hbuild)
      harch hcr hrt hsz63 (Nat.le_trans (cert.bound_le_max fn) hmax) hsw hnoRel hdo hconfEx ?_
    intro baseAddr halign hfit
    obtain ⟨hprog, _, hcodeEnd, hload, hroOk⟩ :=
      x64RoHostOfBuild_loaded {} exports code U.mod.rodata img hbuild baseAddr hfit
    let h := x64RoHostOfBuild {} exports code U.mod.rodata img hbuild baseAddr
    have hinfHost : cert.code.IsInfixAt h.prog k₀ := by
      rcases hinf with ⟨rest, hrest⟩
      refine ⟨rest ++ roDirs, ?_⟩
      rw [hprog, List.drop_append_of_le_length hk₀, ← hrest, List.append_assoc]
    have htablesOk : x64Target.TablesOk h tables :=
      x64_tablesOk_of_roBuild exports code U.mod.rodata img hbuild baseAddr hfit
        (cert.tables_infix hinf) htblNe
    have hconfRo : RoState.Conforms U.mod (img.roStateAt baseAddr) := hroConf baseAddr halign hfit
    have hfnSpec := (cert.fnSpecRo_of_moduleOkRo h (img.roStateAt baseAddr) U.bodyEnv
      U.bodyEnv_ok hconfRo k₀ hinfHost hload.labels_unique
      (hext baseAddr halign hfit) hext_uniq (fun _ hx => nomatch hx) htablesOk hroOk hmemFn).2
    refine ⟨hprog, hcodeEnd, hload,
      U.bodyEnv (img.roStateAt baseAddr) fn (nativeSig abi.args.toList) [i64], hfnSpec, ?_⟩
    intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
    exact hspec0.to_bodyEnv hconfRo hdom hin hscr hnwi hnws hm hdisj

/-- **Closed x86-64 SLRO `RealizationRo` builder** (`ext₀ = []`) targeting
`Amd64.Native.byteSemRo` for any `.rodata` + `.callTable` + `.stackalloc` module. -/
@[expose] public def realizeRo (U : QbeUnitRo) {tables : List CallTable} {nX maxBound : Nat}
    (cert : LinkedCertTablesRo x64Target U.mod tables [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (exports : List Sym) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage {} exports cert.code U.mod.rodata = .ok img)
    (hroConf : RoImgConforms img U.mod)
    (habi : abiClean cert.code = true)
    (hnoRel : noBareRelLabelProg cert.code = true)
    (htblNe : ∀ tbl ∈ tables, ∀ f ∈ tbl.targets, f.isEmpty = false) :
    RealizationRo byteSemRo U :=
  realizeRoOpen U cert hmax cert.code 0 (Nat.zero_le _) ⟨[], List.append_nil _⟩ exports img
    hbuild hroConf habi hnoRel htblNe ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ _ _ _ h => nomatch h)

/-! ## 4. Unified `DirectCertGen` x86-64 Relocated `.data.rel.ro` + `fnAddr` + `callInd` Builder -/

/-- **Closed x86-64 stratified `RealizationRoAt byteSemRoRel` builder** for a single-pass
`DirectCertGen` module with `.rodata`/`.data.rel.ro` vtables, `fnAddr`, and `callInd`. -/
@[expose] public def realizeGenStratified (M : Module) (Γ : RoState → Env)
    {ctx : CompileCtx} {nX maxBound : Nat}
    (cert : DirectCertGen x64Target ctx M [] [] nX maxBound)
    (hmax : maxBound ≤ maxNativeStack)
    (hindFit : ctx.indBudget + x64Target.frame.raBytes ≤ 2 ^ 64)
    (hndFns : (M.fns.map Fn.name).Nodup)
    (exports : List Sym) (img : RoCodeImage)
    (hbuild : assembleX64RoCodeImage {} exports cert.code M.rodata = .ok img)
    (hroConf : RoImgConformsAt img M)
    (_habi : abiClean cert.code = true)
    (hnoRel : noBareRelLabelProg cert.code = true)
    (htblNe : ∀ tbl ∈ ctx.tables, ∀ f ∈ tbl.targets, f.isEmpty = false)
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
    have hsp := assembleX64RoCodeImage_spec {} exports cert.code M.rodata img hbuild
    let roDirs := hsp.choose
    have h1 := hsp.choose_spec
    have h2 := h1.choose_spec
    rcases h2 with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, hnx⟩
    have hok := RoImageOk.of_nxValid hnx
    have hentEx := hok.entry_ok fn hfn
    have hconfBase := x64_conformingCallRoRel_of_dom (extAddr := fun _ => none) (abi := abi)
      (maxBytes := maxNativeArenaBytes) hcr hrt hsz63 hentEx (Nat.le_refl _)
    have hconfEx : HostConfExRoRel x64Machine img (fun _ => none) fn abi dom maxNativeStack :=
      fun ins hdom => hconfBase ins (hspec.arenaDom_of_dom hdom)
    obtain ⟨body, hmemFn, hsw, _, hbodySpec⟩ := hspec
    refine spec_byteSemRoRel_of_fnSpecGen
      (bound := cert.bound fn) (nX := nX) (code := cert.code) (roDirs := roDirs)
      (hostOf := x64RoHostOfBuild {} exports cert.code M.rodata img hbuild)
      harch hcr hrt hsz63 (Nat.le_trans (cert.bound_le_max fn) hmax) hsw hnoRel hdo hconfEx ?_
    intro baseAddr halign hfit
    obtain ⟨hprog, _, hcodeEnd, hload, hroOk⟩ :=
      x64RoHostOfBuild_loaded {} exports cert.code M.rodata img hbuild baseAddr hfit
    let h := x64RoHostOfBuild {} exports cert.code M.rodata img hbuild baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    have hcaOk : x64Target.CodeAddrOk h ro :=
      x64RoHostOfBuild_codeAddrOk {} exports cert.code M.rodata img hbuild baseAddr hfit
    have hinfHost : cert.code.IsInfixAt h.prog 0 := ⟨_, by simpa using hprog.symm⟩
    have htablesOk : x64Target.TablesOk h ctx.tables :=
      x64_tablesOk_of_roBuild exports cert.code M.rodata img hbuild baseAddr hfit
        (cert.tables_infix (k₀ := 0) ⟨[], List.append_nil _⟩) htblNe
    have hconfRo : RoConformsAt M ro := hroConf baseAddr halign hfit
    have hfnSpec := (cert.fnSpecGen_of_stratified (ro := ro) (Γ := Γ ro)
      (Ψ_ext := fun _ _ _ _ _ _ _ => False) hindFit hinfHost hload.labels_unique hndFns
      (fun _ hx => nomatch hx) htablesOk hroOk hcaOk
      (fun _ _ _ _ _ _ _ hf => False.elim hf)
      (fun pre f post hsp => by
        simpa [List.append_nil] using hfns ro hconfRo pre f post hsp)
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hmemFn).2
    refine ⟨hprog, hcodeEnd, hload, Γ ro fn (nativeSig abi.args.toList) [i64], hfnSpec, ?_⟩
    intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
    exact hfnBody hmemFn ro hconfRo _ m _
      (hbodySpec ro hconfRo ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj)

end LeanQbe.T.Amd64.Native
