/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Mix.RoLink
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Native.ByteSemRoCommon

/-!
# Arch-Free SLRO & Relocated `.data.rel.ro` Realization Combinators (`RealizeRoCommon`)

Architecture-independent (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.{X64,AArch64,RISCV}` imports,
`0` `@[extern]`/`unsafe`, `<= std3`) `emitTables` infix extraction, `RoCodeImage` assembled
host-family contract (`RoHostBuildOk`), open/closed `RealizationRo` lifter (`realizeRoOpen_lift`),
and single-pass `DirectCertGen` relocated `.data.rel.ro` + `fnAddr` + `callInd` stratified lifter
(`realizeGenStratified_lift`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open LeanQbe.T LeanQbe.T.Mix LeanQbe.T.AsmV2

/-! ## 1. Generic `IsInfixAt` & `emitTables` Infix Extraction -/

/-- Extending `code` on the right preserves any infix starting at `k ≤ code.length`. -/
public theorem isInfixAt_append_of_le {α : Type _} {xs code tail : List α} {k : Nat}
    (hk : k ≤ code.length) (hinf : xs.IsInfixAt code k) :
    xs.IsInfixAt (code ++ tail) k := by
  rcases hinf with ⟨rest, hrest⟩
  exact ⟨rest ++ tail, by rw [List.drop_append_of_le_length hk, ← hrest, List.append_assoc]⟩

/-- Any non-empty infix of `code` at index `k` satisfies `k ≤ code.length`. -/
public theorem isInfixAt_le_length_of_pos {α : Type _} {xs code : List α} {k : Nat}
    (hpos : 0 < xs.length) (hinf : xs.IsInfixAt code k) :
    k ≤ code.length := by
  rcases hinf with ⟨rest, hrest⟩
  have hlen := congrArg List.length hrest
  simp only [List.length_drop, List.length_append] at hlen; omega

/-- Extending `code` on the right preserves any non-empty infix without an explicit `k ≤` proof. -/
public theorem isInfixAt_append_of_pos {α : Type _} {xs code tail : List α} {k : Nat}
    (hpos : 0 < xs.length) (hinf : xs.IsInfixAt code k) :
    xs.IsInfixAt (code ++ tail) k :=
  isInfixAt_append_of_le (isInfixAt_le_length_of_pos hpos hinf) hinf

/-- Extract per-table `I.frame.emitTable tbl` infix witnesses from `emitTables I tables`. -/
public theorem emitTables_infix_of_flatMap {I : Isa} :
    ∀ {tables : List CallTable} {prog : List I.Directive} {k₀ : Nat},
      (emitTables I tables).IsInfixAt prog k₀ →
      ∀ tbl ∈ tables, ∃ k : Nat, (I.frame.emitTable tbl).IsInfixAt prog k
  | [], _, _, _, _, hm => nomatch hm
  | t₀ :: ts, prog, k₀, hinf, tbl, hm => by
    rcases hinf with ⟨rest, hrest⟩
    dsimp only [emitTables] at hrest
    rw [List.flatMap_cons, List.append_assoc] at hrest
    rcases List.mem_cons.mp hm with rfl | hts
    · exact ⟨k₀, _, hrest⟩
    · refine emitTables_infix_of_flatMap (I := I)
        (k₀ := k₀ + (I.frame.emitTable t₀).length) ?_ tbl hts
      exact ⟨rest, by dsimp only [emitTables]; rw [← List.drop_drop, ← hrest, List.drop_left]⟩

/-- Lift `emitTables I tables` infix in `code` to per-table `emitTable tbl` infixes in
`code ++ tail` whenever each emitted table is non-empty. -/
public theorem emitTable_infix_append_of_emitTables {I : Isa}
    {tables : List CallTable} {code tail : List I.Directive} {k₀ : Nat}
    (hpos : ∀ tbl : CallTable, 0 < (I.frame.emitTable tbl).length)
    (hinf : (emitTables I tables).IsInfixAt code k₀) :
    ∀ tbl ∈ tables, ∃ k : Nat, (I.frame.emitTable tbl).IsInfixAt (code ++ tail) k := fun tbl ht =>
  let ⟨k, hk⟩ := emitTables_infix_of_flatMap hinf tbl ht
  ⟨k, isInfixAt_append_of_pos (hpos tbl) hk⟩

/-! ## 2. Reducible Realization Contract Abbreviations & `RoHostBuildOk` -/

/-- External callee uniqueness and disjointness from internal module functions. -/
public abbrev ExtUniqDisj (fns : List Fn) (ext₀ : List (SigEntry × Nat)) : Prop :=
  (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
  (∀ p ∈ ext₀, p.1.1 ∉ fns.map Fn.name)

/-- Stratified indirect-call `CodeSpecEnv` for all compiled module functions within `indBudget`. -/
public abbrev stratifiedCodeSpec (M : Module) (Γ : RoState → Env) (indBudget : Nat)
    (bounds : List (Sym × Nat)) (ro : RoState) : CodeSpecEnv :=
  codeSpecOfBounds ro (Γ ro) indBudget
    (M.fns.zipWith (fun g b => (g.sig, b)) (bounds.map Prod.snd)).reverse
    (fun _ _ _ _ _ _ _ => False)

/-- Stratified per-function `wpRoInd` obligation over preceding functions in `M.fns`. -/
public abbrev StratifiedFnsOk (M : Module) (Γ : RoState → Env) (indBudget : Nat)
    (bounds : List (Sym × Nat)) : Prop :=
  ∀ (ro : RoState), RoConformsAt M ro →
    ∀ pre f post, M.fns = pre ++ f :: post →
      f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro)
          (codeSpecOfBounds ro (Γ ro) indBudget
            (pre.zipWith (fun g b => (g.sig, b))
              (bounds.take pre.length |>.map Prod.snd)).reverse
            (fun _ _ _ _ _ _ _ => False))
          f.body xs m P E

/-- Stratified body-into-`Γ` closure obligation for exported `[i64]` entry points. -/
public abbrev StratifiedBodyOk (M : Module) (Γ : RoState → Env) (indBudget : Nat)
    (bounds : List (Sym × Nat)) : Prop :=
  ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
    (⟨fn, as, [i64], body⟩ : Fn) ∈ M.fns →
    ∀ (ro : RoState), RoConformsAt M ro →
      ∀ xs m Q,
        Func.wpRoInd ro (Γ ro) (stratifiedCodeSpec M Γ indBudget bounds ro)
          body xs m Q (fun _ _ _ _ => False) →
        Γ ro fn as [i64] xs m Q (fun _ _ _ _ => False)

/-- Target-set-scoped stratified indirect-call `CodeSpecEnv` restricted to `targets`. -/
public abbrev stratifiedCodeSpecTargets (M : Module) (Γ : RoState → Env)
    (targets : List Sym) (indBudget : Nat) (bounds : List (Sym × Nat))
    (ro : RoState) : CodeSpecEnv :=
  codeSpecOfBounds ro (Γ ro) indBudget
    ((M.fns.zipWith (fun g b => (g.sig, b)) (bounds.map Prod.snd)).reverse.filter
      (fun e => targets.contains e.1.1))
    (fun _ _ _ _ _ _ _ => False)

/-- Target-set-scoped stratified body-into-`Γ` closure obligation for exported `[i64]` entries. -/
public abbrev StratifiedBodyOkTargets (M : Module) (Γ : RoState → Env)
    (targets : List Sym) (indBudget : Nat) (bounds : List (Sym × Nat)) : Prop :=
  ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
    (⟨fn, as, [i64], body⟩ : Fn) ∈ M.fns →
    ∀ (ro : RoState), RoConformsAt M ro →
      ∀ xs m Q,
        Func.wpRoInd ro (Γ ro) (stratifiedCodeSpecTargets M Γ targets indBudget bounds ro)
          body xs m Q (fun _ _ _ _ => False) →
        Γ ro fn as [i64] xs m Q (fun _ _ _ _ => False)

/-- Arch-free host-family witness for an assembled NX `RoCodeImage` over `M : NativeMachine`. -/
public structure RoHostBuildOk (M : NativeMachine) (semRo semRoRel : RoNativeSem)
    (exports : List Sym) (code : List M.abi.T.Directive) (img : RoCodeImage)
    (hostOf : Int64 → M.abi.T.mach.Host) : Prop where
  nxValid : img.nxValid exports = true
  host_loaded : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    let h := hostOf baseAddr
    (∃ tail, M.abi.T.mach.prog h = code ++ tail) ∧
    M.abi.T.LabelsUnique h ∧
    M.abi.T.RoAddrOk h (img.roStateAt baseAddr) ∧
    M.abi.T.CodeAddrOk h (img.roStateAtWith baseAddr (fun _ => none))
  lift_ro : ∀ {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat},
    bound ≤ maxNativeStack → abi.scratchWellFormed = true →
    HostConfExRo M img entry abi domOk maxNativeStack →
    (∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        M.abi.T.FnSpecRo h (img.roStateAt baseAddr) entry spec bound nX ∧
        ArenaSpecLiftNoWrap (img.roMemAt baseAddr) abi domOk Q spec) →
    img.Spec semRo domOk entry abi Q
  lift_roRel : ∀ {entry : String} {abi : NativeAbi} {domOk : NativeDom} {Q : NativePost}
    {bound nX : Nat},
    bound ≤ maxNativeStack → abi.scratchWellFormed = true →
    HostConfExRoRel M img (fun _ => none) entry abi domOk maxNativeStack →
    (∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := hostOf baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        M.abi.T.FnSpecGen h (some ro) (M.abi.T.mach.labelAddr h entry) spec bound nX ∧
        ArenaSpecLiftNoWrap ro.mem abi domOk Q spec) →
    img.Spec semRoRel domOk entry abi Q

/-! ## 3. Shared Open & Closed `RealizationRo` Combinators -/

section OpenRealize
variable {M : NativeMachine} [PostPairOkTablesRo M.abi.T]
  {L : LowInitStateOps M.abi} (hBaseEq : L.arenaBase = M.arenaBase) (hL : LowInitStateOk M.addrEq L)
  {semRo semRoRel : RoNativeSem} (U : QbeUnitRo) {tables : List CallTable}
  {ext₀ : List (SigEntry × Nat)} {nX maxBound : Nat}
  (cert : LinkedCertTablesRo M.abi.T U.mod tables ext₀ [] nX maxBound)
  (hmax : maxBound ≤ maxNativeStack)
  (code : List M.abi.T.Directive) (k₀ : Nat) (hk₀ : k₀ ≤ code.length)
  (hinf : cert.code.IsInfixAt code k₀)
  (exports : List Sym) (img : RoCodeImage) (hostOf : Int64 → M.abi.T.mach.Host)
  (hbuildOk : RoHostBuildOk M semRo semRoRel exports code img hostOf)
  (hroConf : RoImgConforms img U.mod)
  (htables : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    ∀ {kT : Nat}, (emitTables M.abi.T.toIsa tables).IsInfixAt code kT →
      M.abi.T.TablesOk (hostOf baseAddr) tables)
  (hext_uniq : ExtUniqDisj U.mod.fns ext₀)
  (hext : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    let h := hostOf baseAddr
    ∀ p ∈ ext₀,
      M.abi.T.FnSpecRo h (img.roStateAt baseAddr) p.1.1
        (U.bodyEnv (img.roStateAt baseAddr) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
include hBaseEq hL cert hmax code k₀ hk₀ hinf hostOf hbuildOk hroConf htables hext_uniq hext

public theorem realizeRoOpen_lift {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ exports) (hspec : QbeCallSpecRo U fn abi dom post) :
    img.Spec semRo dom fn abi post := by
  have hok := RoImageOk.of_nxValid hbuildOk.nxValid
  have hconfBase := conformingCallRo_of_dom_core M hBaseEq hL (abi := abi)
    (maxBytes := maxNativeArenaBytes) hok.code_le_ro hok.ro_le_size hok.size_lt
    (hok.entry_ok fn hfn) (Nat.le_refl _)
  have hconfEx : HostConfExRo M img fn abi dom maxNativeStack :=
    fun ins hdom => hconfBase ins (hspec.arenaDom_of_dom hdom)
  have hspec0 := hspec
  obtain ⟨_, hmemFn, hsw, _, _⟩ := hspec
  refine hbuildOk.lift_ro (bound := cert.bound fn) (nX := nX)
    (Nat.le_trans (cert.bound_le_max fn) hmax) hsw hconfEx fun baseAddr halign hfit => ?_
  obtain ⟨⟨_, hprog⟩, hlblUniq, hroOk, _⟩ := hbuildOk.host_loaded baseAddr halign hfit
  let h := hostOf baseAddr
  have hinfHost : cert.code.IsInfixAt (M.abi.T.mach.prog h) k₀ :=
    hprog ▸ isInfixAt_append_of_le hk₀ hinf
  have hconfRo := hroConf baseAddr halign hfit
  have hfnSpec := (cert.fnSpecRo_of_moduleOkRo h (img.roStateAt baseAddr) U.bodyEnv
    U.bodyEnv_ok hconfRo k₀ hinfHost hlblUniq (hext baseAddr halign hfit) hext_uniq
    (fun _ hx => nomatch hx) (htables baseAddr halign hfit (cert.tables_infix hinf))
    hroOk hmemFn).2
  exact ⟨_, hfnSpec, fun _ hdom _ _ hin hscr hnwi hnws _ hm hdisj =>
    hspec0.to_bodyEnv hconfRo hdom hin hscr hnwi hnws hm hdisj⟩

end OpenRealize

/-! ## 4. Shared Stratified `DirectCertGen` Relocated `.data.rel.ro` + `callInd` Combinator -/

section StratifiedRealize
variable {N : NativeMachine} [PostPairOkGen N.abi.T]
  {L : LowInitStateOps N.abi} (hBaseEq : L.arenaBase = N.arenaBase) (hL : LowInitStateOk N.addrEq L)
  {semRo semRoRel : RoNativeSem} (M : Module) (Γ : RoState → Env)
  {ctx : CompileCtx} {nX maxBound : Nat}
  (cert : DirectCertGen N.abi.T ctx M [] [] nX maxBound)
  (hmax : maxBound ≤ maxNativeStack)
  (hindFit : ctx.indBudget + N.abi.T.frame.raBytes ≤ 2 ^ 64)
  (hndFns : (M.fns.map Fn.name).Nodup)
  (exports : List Sym) (img : RoCodeImage) (hostOf : Int64 → N.abi.T.mach.Host)
  (hbuildOk : RoHostBuildOk N semRo semRoRel exports cert.code img hostOf)
  (hroConf : RoImgConformsAt img M)
  (htables : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
    baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
    ∀ {kT : Nat}, (emitTables N.abi.T.toIsa ctx.tables).IsInfixAt cert.code kT →
      N.abi.T.TablesOk (hostOf baseAddr) ctx.tables)
  (hfns : StratifiedFnsOk M Γ ctx.indBudget cert.bounds)
include hBaseEq hL hmax hindFit hndFns hostOf hbuildOk hroConf htables hfns

private theorem realizeGenStratified_lift_core (Ψ : RoState → CodeSpecEnv)
    (hfnBody : ∀ {fn : Sym} {as : List Ty} {body : Func as [i64]},
      (⟨fn, as, [i64], body⟩ : Fn) ∈ M.fns →
      ∀ (ro : RoState), RoConformsAt M ro →
        ∀ xs m Q,
          Func.wpRoInd ro (Γ ro) (Ψ ro) body xs m Q (fun _ _ _ _ => False) →
          Γ ro fn as [i64] xs m Q (fun _ _ _ _ => False))
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost} (hfn : fn ∈ exports)
    (hspec : QbeCallSpecRoAt M Γ Ψ fn abi dom post) :
    img.Spec semRoRel dom fn abi post := by
  have hok := RoImageOk.of_nxValid hbuildOk.nxValid
  have hconfBase := conformingCallRoRel_of_dom_core N hBaseEq hL (extAddr := fun _ => none)
    (abi := abi) (maxBytes := maxNativeArenaBytes) hok.code_le_ro hok.ro_le_size hok.size_lt
    (hok.entry_ok fn hfn) (Nat.le_refl _)
  have hconfEx : HostConfExRoRel N img (fun _ => none) fn abi dom maxNativeStack :=
    fun ins hdom => hconfBase ins (hspec.arenaDom_of_dom hdom)
  obtain ⟨_, hmemFn, hsw, _, hbodySpec⟩ := hspec
  refine hbuildOk.lift_roRel (bound := cert.bound fn) (nX := nX)
    (Nat.le_trans (cert.bound_le_max fn) hmax) hsw hconfEx fun baseAddr halign hfit => ?_
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  let h := hostOf baseAddr
  let ro := img.roStateAtWith baseAddr (fun _ => none)
  have hinfHost : cert.code.IsInfixAt (N.abi.T.mach.prog h) 0 :=
    ⟨tail, by rw [List.drop_zero]; exact hprog.symm⟩
  have hconfRo := hroConf baseAddr halign hfit
  have hfnSpec := (cert.fnSpecGen_of_stratified (ro := ro) (Γ := Γ ro)
    (Ψ_ext := fun _ _ _ _ _ _ _ => False) hindFit hinfHost hlblUniq hndFns
    (fun _ hx => nomatch hx)
    (htables baseAddr halign hfit (cert.tables_infix (k₀ := 0) ⟨[], List.append_nil _⟩))
    hroOk hcaOk (fun _ _ _ _ _ _ _ hf => False.elim hf)
    (fun pre f post hsp => by simpa [List.append_nil] using hfns ro hconfRo pre f post hsp)
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hmemFn).2
  exact ⟨_, hfnSpec, fun ins hdom inB scrB hin hscr hnwi hnws m hm hdisj =>
    hfnBody hmemFn ro hconfRo _ m _
      (hbodySpec ro hconfRo ins hdom inB scrB hin hscr hnwi hnws m hm hdisj)⟩

public theorem realizeGenStratified_lift
    (hfnBody : StratifiedBodyOk M Γ ctx.indBudget cert.bounds)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost} (hfn : fn ∈ exports)
    (hspec : QbeCallSpecRoAt M Γ (stratifiedCodeSpec M Γ ctx.indBudget cert.bounds)
      fn abi dom post) :
    img.Spec semRoRel dom fn abi post :=
  realizeGenStratified_lift_core hBaseEq hL M Γ cert hmax hindFit hndFns exports img hostOf
    hbuildOk hroConf htables hfns (stratifiedCodeSpec M Γ ctx.indBudget cert.bounds)
    hfnBody hfn hspec

public theorem realizeGenStratifiedTargets_lift (targets : List Sym)
    (hfnBody : StratifiedBodyOkTargets M Γ targets ctx.indBudget cert.bounds)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost} (hfn : fn ∈ exports)
    (hspec : QbeCallSpecRoAt M Γ
      (stratifiedCodeSpecTargets M Γ targets ctx.indBudget cert.bounds) fn abi dom post) :
    img.Spec semRoRel dom fn abi post :=
  realizeGenStratified_lift_core hBaseEq hL M Γ cert hmax hindFit hndFns exports img hostOf
    hbuildOk hroConf htables hfns
    (stratifiedCodeSpecTargets M Γ targets ctx.indBudget cert.bounds) hfnBody hfn hspec

end StratifiedRealize

end LeanQbe.T.Native
