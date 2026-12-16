/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainGen
public import LeanQbe.T.MainLink
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.RodataLemmas
import LeanQbe.T.AbiLemmas
import LeanQbe.T.RegaLemmas4

/-!
# Unified Generalized Soundness, Linking & Stratified Indirect-Call Certificates (`MainLinkGen`)

Architecture-independent (`0` `Amd64`/`Arm64`, `0` `Live`/`Spill`/`MainHints`, `<= std3`)
soundness and linking engine for `LeanQbe.T.MainGen`:

* `Target.FnSpecGen.mono_bound` and `postPairOkGen_of_none`.
* Exact equivalence of `compileModuleGen` with legacy `compileModule` and `compileModuleTables`.
* `RoState.ConformsAt` and `ModuleOkRoInd` (SLRO `.rodata`/`.data.rel.ro` + `ro.codeAddr` + `Ψ`).
* `codeSpecOfBounds` & `codeSpecOk_of_bounds`: stratified indirect-call contract construction.
* `compileGenDirectAux_sound`, `compileGenDirectAux_sound_stratified`, and `compileGen_sound`:
  master soundness theorems lifting `compileModuleGen` to `Target.FnSpecGen`.
* `CompiledGen`, `CompiledChunkGen`, `ChunkGen` (`.acyc` | `.recBudgetSCC`), `checkLinkListGen`,
  and `linkCompiledListGen`: unified multi-chunk linking infrastructure.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open Std Std.ExtHashMap

/-! ## 1. `Target.FnSpecGen` Bound Monotonicity & `PostPairOkGen` Default -/

private theorem fnSpecAtStep_mono_bound {T : Target} {h : T.mach.Host} {addr : T.mach.Addr}
    {as bs : List Ty} {args : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    {n n' nX : Nat} {s : T.mach.MData} {ra : T.mach.Addr} {Fframe : Mem 64 → Prop}
    (hf : ∀ (F : Mem 64 → Prop), T.FnSpecAtStep h addr args m Q X n nX s ra (F ⋆ Fframe))
    (hn : n ≤ n') (hn' : n' + T.frame.raBytes ≤ 2 ^ 64) :
    T.FnSpecAtStep h addr args m Q X n' nX s ra Fframe := by
  intro ha hr hsp hmem
  let sp := T.mach.getGpr s T.frame.sp
  let pad := region (sp - BitVec.ofNat 64 n') (n' - n)
  have eaddr : sp - BitVec.ofNat 64 n' + BitVec.ofNat 64 (n' - n) = sp - BitVec.ofNat 64 n := by
    grind
  have hsplit : region (sp - BitVec.ofNat 64 n') n' =
      (pad ⋆ region (sp - BitVec.ofNat 64 n) n) := by
    have := region_split (a := sp - BitVec.ofNat 64 n') (n1 := n' - n) (n2 := n) (by omega)
    grind
  have hmem' : (T.mach.mem s =⋆ Eq m ⋆ T.Entry sp ra n ⋆ (pad ⋆ Fframe)) := by
    have heq : (Eq m ⋆ T.Entry sp ra n' ⋆ Fframe) =
        (Eq m ⋆ T.Entry sp ra n ⋆ (pad ⋆ Fframe)) := by
      dsimp only [Target.Entry]; rw [hsplit]; ac_rfl
    exact heq ▸ hmem
  refine eventually_weaken _ _ _ _ ?_ (hf pad ha hr hsp hmem')
  rintro st (⟨hpc, rets, m', hQ, hrets, hres, hm⟩ |
    ⟨sym', cs, xs, m', hX', hd, hpc, has, hsp', ra', n'', F, hn'', hb'', hra', hm⟩)
  · refine Or.inl ⟨hpc, rets, m', hQ, hrets, hres, ?_⟩
    have hsplit' : T.Exit sp n' = (pad ⋆ T.Exit sp n) := by
      dsimp only [Target.Exit]
      have := region_split (a := sp - BitVec.ofNat 64 n')
        (n1 := n' - n) (n2 := n + T.frame.raBytes) (by omega)
      grind
    have heq : (Eq m' ⋆ T.Exit sp n' ⋆ Fframe) =
        (Eq m' ⋆ T.Exit sp n ⋆ (pad ⋆ Fframe)) := by
      rw [hsplit']; ac_rfl
    exact heq ▸ hm
  · refine Or.inr ⟨sym', cs, xs, m', hX', hd, hpc, has, hsp', ra', n'', F ⋆ pad,
      hn'', hb'', hra', ?_⟩
    have heq : (Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n'' ⋆
          F ⋆ (pad ⋆ Fframe)) =
        (Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n'' ⋆
          (F ⋆ pad) ⋆ Fframe) := by ac_rfl
    exact heq ▸ hm

/-- Stack-bound monotonicity for `Target.FnSpecGen`: any function safe with bound `n` is safe
with any larger bound `n' ≥ n` satisfying `n' + raBytes ≤ 2^64`. -/
theorem Target.FnSpecGen.mono_bound {T : Target} {h : T.mach.Host} {ro? : Option RoState}
    {addr : T.mach.Addr} {as bs : List Ty} {spec : Spec as bs} {n n' nX : Nat}
    (hf : T.FnSpecGen h ro? addr spec n nX) (hn : n ≤ n')
    (hn' : n' + T.frame.raBytes ≤ 2 ^ 64) :
    T.FnSpecGen h ro? addr spec n' nX := by
  cases ro? with
  | none =>
    intro args m Q X hspec s ra R
    exact fnSpecAtStep_mono_bound (fun F => hf args m Q X hspec s ra (F ⋆ R)) hn hn'
  | some ro =>
    intro args m Q X hspec s ra R
    refine fnSpecAtStep_mono_bound (fun F ha hr hsp hm => ?_) hn hn'
    have hm' : (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆
        (Eq ro.mem ⋆ (F ⋆ R))) := sep_cast hm (by ac_rfl)
    refine eventually_weaken _ _ _ _ ?_ (hf args m Q X hspec s ra (F ⋆ R) ha hr hsp hm')
    rintro st (⟨hpc, rets, m', hQ, hrets, hres, hmOut⟩ |
      ⟨sym', cs, xs, m', hX', hd, hpc, has, hsp', ra', n'', F', hn'', hb'', hra', hmOut⟩)
    · exact Or.inl ⟨hpc, rets, m', hQ, hrets, hres, sep_cast hmOut (by ac_rfl)⟩
    · exact Or.inr ⟨sym', cs, xs, m', hX', hd, hpc, has, hsp', ra', n'', F', hn'', hb'', hra',
        sep_cast hmOut (by ac_rfl)⟩

/-- Default `PostPairOkGen` for any target whose `postPair? = none`. -/
theorem postPairOkGen_of_none (T : Target) (hnone : T.toIsa.postPair? = none) :
    PostPairOkGen T where
  label_mem ds _ hm := by dsimp [Isa.postPair]; rw [hnone]; exact hm
  lowerFn_gen_correct host hints E tables ro f Γ Ψ n nX indBound bound {_ _}
      hwf hl hc hu hfr hn hcal hex htables hro hca hcs := by
    dsimp [Isa.postPair] at hc; rw [hnone] at hc
    exact Rega.lowerFn_gen_correct T host hints E tables ro f Γ Ψ n nX indBound bound
      hwf hl hc hu hfr hn hcal hex htables hro hca hcs

/-! ## 2. `checkAndBoundExtGen` Soundness & Legacy Equivalence Theorems -/

theorem checkAndBoundExtGen_eq_tables {I : Isa} {raBytes : Nat} {exits : List Sym} {nX : Nat}
    {indBudget : Nat} {bounds : List (SigEntry × Nat)} {h : I.Hints} {ext : Rega.Ext}
    {fnTables : List CallTable} (hci : ext.hasCallInd = false) :
    checkAndBoundExtGen I raBytes exits nX indBudget bounds h ext fnTables =
      checkAndBoundExtTables I raBytes exits nX bounds h ext fnTables := by
  dsimp only [checkAndBoundExtGen, checkAndBoundExtTables]
  cases calleesBound (Rega.effFrame I h ext fnTables) raBytes bounds ext.callees with
  | none => rfl
  | some n₁ => simp [hci]

theorem checkAndBoundExtGen_spec {I : Isa} {raBytes : Nat} {exits : List Sym} {nX : Nat}
    {indBudget : Nat} {bounds : List (SigEntry × Nat)} {h : I.Hints} {ext : Rega.Ext}
    {fnTables : List CallTable} {n : Nat}
    (hc : checkAndBoundExtGen I raBytes exits nX indBudget bounds h ext fnTables = some n) :
    Rega.effFrame I h ext fnTables ≤ n ∧ n + raBytes ≤ 2 ^ 64 ∧
      (∀ g ∈ ext.callees, ∃ bg, lookupBound bounds g = some bg ∧
        Rega.effFrame I h ext fnTables + raBytes + bg ≤ n) ∧
      (∀ g ∈ ext.exits, g ∈ exits ∧ nX ≤ n) ∧
      (ext.hasCallInd = true → Rega.effFrame I h ext fnTables + raBytes + indBudget ≤ n) := by
  dsimp only [checkAndBoundExtGen] at hc
  cases hcb : calleesBound (Rega.effFrame I h ext fnTables) raBytes bounds ext.callees with
  | none => rw [hcb] at hc; cases hc
  | some n₁ =>
    rw [hcb] at hc
    cases hex : ext.exits.all (fun g => exits.contains g) with
    | false => rw [hex] at hc; cases hc
    | true =>
      rw [hex] at hc; simp only [↓reduceIte] at hc
      let n₂ := if ext.exits.isEmpty then n₁ else Nat.max n₁ nX
      let n₃ := if ext.hasCallInd then
        Nat.max n₂ (Rega.effFrame I h ext fnTables + raBytes + indBudget) else n₂
      change (if Nat.ble (n₃ + raBytes) (2 ^ 64) = true then some n₃ else none) = some n at hc
      cases hble : Nat.ble (n₃ + raBytes) (2 ^ 64) with
      | false => rw [hble] at hc; cases hc
      | true =>
        rw [hble] at hc; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        have hle12 : n₁ ≤ n₂ := by
          dsimp only [n₂]; cases ext.exits.isEmpty <;> simp [Nat.le_max_left]
        have hle23 : n₂ ≤ n₃ := by
          dsimp only [n₃]; cases ext.hasCallInd <;> simp [Nat.le_max_left]
        have hle13 : n₁ ≤ n₃ := Nat.le_trans hle12 hle23
        refine ⟨Nat.le_trans (calleesBound_ge hcb) hle13, Nat.le_of_ble_eq_true hble,
          fun g hg => let ⟨bg, hbg, hbd⟩ := calleesBound_mem hcb g hg
            ⟨bg, hbg, Nat.le_trans hbd hle13⟩,
          fun g hg => ⟨by simpa using List.all_eq_true.mp hex g hg, ?_⟩,
          fun hci => by dsimp only [n₃]; simp [hci, Nat.le_max_right]⟩
        have hne : ext.exits.isEmpty = false := by
          cases he : ext.exits with | nil => simp [he] at hg | cons _ _ => rfl
        have hnX : nX ≤ n₂ := by dsimp only [n₂]; simp [hne, Nat.le_max_right]
        exact Nat.le_trans hnX hle23

/-- `compileModuleGen` at `CompileCtx.legacy` equals legacy `compileModule` verbatim. -/
theorem compileModuleGen_eq_compileModule (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fs : List Fn) (hs : List I.Hints) :
    compileModuleGen CompileCtx.legacy I lt raBytes extCallees exits nX fs hs =
      compileModule I lt raBytes extCallees exits nX fs hs := by
  dsimp only [compileModuleGen, compileModuleGenAux, CompileCtx.legacy]
  cases compileModule I lt raBytes extCallees exits nX fs hs <;> rfl

/-- `compileModuleGen` at `CompileCtx.tablesOnly tables` equals legacy `compileModuleTables`. -/
theorem compileModuleGen_eq_compileModuleTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List Fn) (hs : List I.Hints) :
    compileModuleGen (CompileCtx.tablesOnly tables) I lt raBytes extCallees exits nX fs hs =
      compileModuleTables I lt raBytes extCallees exits nX tables fs hs := by
  dsimp only [compileModuleGen, compileModuleGenAux, CompileCtx.tablesOnly, compileModuleTables]
  cases compileModuleTablesAux I lt raBytes extCallees exits nX tables fs hs with
  | error e => rfl
  | ok p =>
    rcases p with ⟨cs, bs⟩
    cases tables with
    | nil => simp [emitTables]
    | cons _ _ => rfl

theorem compileModuleGenDirectAux_bounds_names {ctx : CompileCtx} {I : Isa} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hs : List I.Hints}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModuleGenDirectAux ctx I raBytes extCallees exits nX fs hs = .ok (code, bounds) →
      bounds.map Prod.fst = fs.map Fn.name
  | _, [], [], _, _, h => by dsimp only [compileModuleGenDirectAux] at h; cases h; rfl
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by
    dsimp only [compileModuleGenDirectAux] at h; cases h
  | extCallees, f :: fs, hint :: hs, _, _, h => by
    dsimp only [compileModuleGenDirectAux] at h
    split at h; · cases h
    split at h; · cases h
    cases ht : checkTablesIn f.tables ctx.tables with
    | false => simp [ht] at h
    | true =>
      simp only [ht, ↓reduceIte] at h
      cases hl : Rega.lowerFn I hint f.ext f f.tables with
      | error _ => simp [hl] at h
      | ok c =>
        cases hcb : checkAndBoundExtGen I raBytes exits nX ctx.indBudget extCallees
            hint f.ext f.tables with
        | none => simp [hl, hcb] at h
        | some b =>
          simp only [hl, hcb] at h
          cases hrest : compileModuleGenDirectAux ctx I raBytes ((f.sig, b) :: extCallees)
              exits nX fs hs with
          | error _ => simp [hrest] at h
          | ok res =>
            rcases res with ⟨cs, bs⟩
            simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            simpa [List.map_cons] using compileModuleGenDirectAux_bounds_names hrest

/-! ## 3. Relocated SLRO Conformance (`RoState.ConformsAt`) & `ModuleOkRoInd` -/

/-- Read-only state `ro` conforms to module `M` with resolved `.data.rel.ro` relocations
(`.fnPtr` via `ro.codeAddr`, `.roPtr` via `ro.addr`) and distinct `.rodata` names. -/
@[expose] def RoState.ConformsAt (M : Module) (ro : RoState) : Prop :=
  M.roNames.Nodup ∧ ∃ R : Mem 64 → Prop, (rodataMemAt ro.addr ro.codeAddr M.rodata ⋆ R) ro.mem

/-- Acyclic module soundness with relocated SLRO `.rodata`/`.data.rel.ro` (`RoState.ConformsAt`),
Harvard code-address environment (`ro.codeAddr`), and indirect-call spec environment `Ψ`. -/
structure ModuleOkRoInd (Γ : RoState → Env) (Ψ : RoState → CodeSpecEnv) (M : Module) : Prop where
  allNodup : M.allNamesNodup
  roWf : M.rodataWf
  fnsOk : ∀ ro, RoState.ConformsAt M ro →
    CodeSpec.Conforms ro (Γ ro) (Ψ ro) →
    ∀ pre fn post, M.fns = pre ++ fn :: post →
      fn.Wf ∧
      fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
      fn.roOk M.roNames ∧
      ∀ xs m Q X, Γ ro fn.name fn.as fn.rs xs m Q X →
        Func.wpRoInd ro (Γ ro) (Ψ ro) fn.body xs m Q X

/-! ## 4. Stratified Indirect-Call Environment (`codeSpecOfBounds`) & Soundness -/

/-- Stratified indirect-call specification environment combining external callbacks `Ψ_ext` with
all already-compiled functions in `extCallees` whose stack bound `≤ indBudget`. -/
@[expose] def codeSpecOfBounds (ro : RoState) (Γ : Env) (indBudget : Nat)
    (extCallees : List (SigEntry × Nat)) (Ψ_ext : CodeSpecEnv) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    Ψ_ext p as bs xs m Q X ∨
    ∃ e ∈ extCallees, e.1.2.1 = as ∧ e.1.2.2 = bs ∧ e.2 ≤ indBudget ∧
      ro.codeAddr e.1.1 = some p ∧ Γ e.1.1 as bs xs m Q X

/-- Every function in `extCallees` with bound `≤ indBudget` (plus any external callback in `Ψ_ext`)
satisfies `Target.CodeSpecOk` under `codeSpecOfBounds`. -/
theorem codeSpecOk_of_bounds {T : Target} {host : T.mach.Host} {ro : RoState} {Γ : Env}
    {indBudget nX : Nat} {extCallees : List (SigEntry × Nat)} {Ψ_ext : CodeSpecEnv}
    (hindFit : indBudget + T.frame.raBytes ≤ 2 ^ 64)
    (hca : T.CodeAddrOk host ro)
    (hcsExt : T.CodeSpecOk host ro Ψ_ext indBudget nX)
    (hext : ∀ p ∈ extCallees, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX) :
    T.CodeSpecOk host ro (codeSpecOfBounds ro Γ indBudget extCallees Ψ_ext) indBudget nX := by
  intro p as bs args m Q X hspec s ra R
  rcases hspec with hExt | ⟨e, heMem, rfl, rfl, hle, haddr, hΓ⟩
  · exact hcsExt p as bs args m Q X hExt s ra R
  · have hfn : T.FnSpecGen host (some ro) (T.mach.labelAddr host e.1.1)
        (Γ e.1.1 e.1.2.1 e.1.2.2) indBudget nX :=
      (hext e heMem).mono_bound hle hindFit
    have hpc : T.mach.ofBits p = T.mach.labelAddr host e.1.1 := by
      rw [← hca e.1.1 p haddr, T.mach.ofBits_addrBits (T.mach.addrValid_labelAddr host e.1.1)]
    rw [hpc]
    exact hfn args m Q X hΓ s ra R

private theorem lowerFn_head_eq_gen {I : Isa} {h : I.Hints} {E : Rega.Ext}
    {tables : List CallTable} {f : Fn} {c : List I.Directive}
    (hl : Rega.lowerFn I h E f tables = .ok c) : c.head? = some (I.frame.label f.name) := by
  unfold Rega.lowerFn at hl; split at hl; · cases hl
  · cases hal : I.assignArgs f.as with
    | none => simp [hal] at hl
    | some argLocs =>
      cases hrl : I.assignRets f.rs with
      | none => simp [hal, hrl] at hl
      | some _ =>
        simp only [hal, hrl] at hl
        cases hb : Rega.bindAbiParams I argLocs 0
            { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } with
        | none => simp [hb] at hl
        | some _ =>
          simp only [hb] at hl; split at hl
          · simp only [Except.ok.injEq] at hl; subst hl; rfl
          · cases hl

private theorem defined_of_lowerFn_gen {T : Target} [PostPairOkGen T]
    {host : T.mach.Host} {hints : T.toIsa.Hints} {E : Rega.Ext}
    {tables : List CallTable} {f : Fn} {origCode : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn T.toIsa hints E f tables = .ok origCode)
    (hc : (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀) :
    T.Defined host f.name := by
  have hhd := lowerFn_head_eq_gen hl
  have hmem0 : T.frame.label f.name ∈ origCode := by
    cases origCode with | nil => simp at hhd | cons _ _ => simp at hhd; subst hhd; simp
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (PostPairOkGen.label_mem origCode f.name hmem0)
  have hilt : i < (T.toIsa.postPair origCode).length := by
    cases Nat.lt_or_ge i (T.toIsa.postPair origCode).length with
    | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hi
  rw [List.getElem?_eq_getElem hilt] at hi
  exact ⟨k₀ + i, (List.isInfixAt_iff_getElem?.mp hc i hilt).trans hi⟩

/-- **Master direct soundness theorem** for `compileModuleGenDirectAux` with a fixed indirect-call
environment `Ψ : CodeSpecEnv`: lifts every compiled function directly to `Target.FnSpecGen`. -/
theorem compileGenDirectAux_sound {T : Target} [PostPairOkGen T]
    (ctx : CompileCtx) (host : T.mach.Host) (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (exits : List Sym) (nX : Nat)
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host ctx.tables)
    (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcs : ctx.caps.allowCallInd = true → T.CodeSpecOk host ro Ψ ctx.indBudget nX) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints} {extCallees : List (SigEntry × Nat)}
      {code : List T.Directive} {bounds : List (Sym × Nat)} {k₀ : Nat},
      compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes extCallees exits nX fs hints =
        .ok (code, bounds) →
      code.IsInfixAt (T.mach.prog host) k₀ → T.LabelsUnique host →
      (fs.map Fn.name).Nodup →
      (∀ f ∈ fs, f.Wf ∧
        ∀ xs m P E, Γ f.name f.as f.rs xs m P E → Func.wpRoInd ro Γ Ψ f.body xs m P E) →
      (∀ p ∈ extCallees, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX) →
      (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) →
      (∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) →
      ∀ p ∈ bounds, ∃ f ∈ fs, p.1 = f.name ∧ T.Defined host p.1 ∧
        T.FnSpecGen host (some ro) (T.mach.labelAddr host p.1) (Γ f.name f.as f.rs) p.2 nX
  | [], [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, hp => by
    dsimp only [compileModuleGenDirectAux] at hcm; cases hcm; cases hp
  | [], _ :: _, _, _, _, _, hcm, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, _ => by
    dsimp only [compileModuleGenDirectAux] at hcm; cases hcm
  | f :: fs, hint :: hints, extCallees, _, _, _, hcm, hc, hu, hfsnd, hfns,
      hext, hext_eq, hext_disj, p, hp => by
    have hfsnd' := List.nodup_cons.mp hfsnd
    obtain ⟨hfwf, hfwp⟩ := hfns f List.mem_cons_self
    dsimp only [compileModuleGenDirectAux] at hcm
    split at hcm; · cases hcm
    rename_i hciGuard
    split at hcm; · cases hcm
    cases htin : checkTablesIn f.tables ctx.tables with
    | false => simp [htin] at hcm
    | true =>
      simp only [htin, ↓reduceIte] at hcm
      cases hl : Rega.lowerFn T.toIsa hint f.ext f f.tables with
      | error _ => simp [hl] at hcm
      | ok c =>
        cases hchk : checkAndBoundExtGen T.toIsa T.frame.raBytes exits nX ctx.indBudget
            extCallees hint f.ext f.tables with
        | none => simp [hl, hchk] at hcm
        | some b =>
          simp only [hl, hchk] at hcm
          cases hrest : compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes
              ((f.sig, b) :: extCallees) exits nX fs hints with
          | error _ => simp [hrest] at hcm
          | ok res =>
            rcases res with ⟨cs, bs⟩
            simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at hcm
            rcases hcm with ⟨rfl, rfl⟩
            obtain ⟨hc_inf, hcs_inf⟩ := List.IsInfixAt.append hc
            obtain ⟨hfr, hn, hcal_b, hex_b, hind_b⟩ := checkAndBoundExtGen_spec hchk
            let bound : Sym → Nat := fun g =>
              match extCallees.find? (fun q => q.1.1 == g) with | some q => q.2 | none => 0
            have hcal : ∀ g as bs', (g, as, bs') ∈ f.ext.callees →
                T.FnSpecRo host ro g (Γ g as bs') (bound g) nX ∧
                Rega.effFrame T.toIsa hint f.ext f.tables + T.frame.raBytes + bound g ≤ b := by
              intro g as bs' hg
              obtain ⟨bg, hlk, hle⟩ := hcal_b (g, as, bs') hg
              have hmem := lookupBound_mem hlk
              have hbd_eq : bound g = bg := by
                dsimp only [bound]
                cases hfnd : extCallees.find? (fun q => q.1.1 == g) with
                | none => have hnot := List.find?_eq_none.mp hfnd _ hmem; simp at hnot
                | some q =>
                  exact hext_eq q (List.mem_of_find?_eq_some hfnd) _ hmem
                    (beq_iff_eq.mp (find?_pred (p := fun q : SigEntry × Nat => q.1.1 == g) hfnd))
              rw [hbd_eq]; exact ⟨hext _ hmem, hle⟩
            have hex : ∀ g ∈ f.ext.exits, T.Defined host g ∧ nX ≤ b :=
              fun g hg => let ⟨hgm, hle⟩ := hex_b g hg; ⟨hexits g hgm, hle⟩
            have hcsF : f.ext.hasCallInd = true →
                T.CodeSpecOk host ro Ψ ctx.indBudget nX ∧
                Rega.effFrame T.toIsa hint f.ext f.tables +
                  T.frame.raBytes + ctx.indBudget ≤ b := by
              intro hci
              have hallow : ctx.caps.allowCallInd = true := by
                cases ha : ctx.caps.allowCallInd
                · simp [ha, hci] at hciGuard
                · rfl
              exact ⟨hcs hallow, hind_b hci⟩
            have hfn_spec : T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
                (Γ f.name f.as f.rs) b nX :=
              Target.FnSpecGen.of_spec hfwp
                (PostPairOkGen.lowerFn_gen_correct host hint f.ext f.tables ro f Γ Ψ b nX
                  ctx.indBudget bound hfwf hl hc_inf hu hfr hn hcal hex
                  (htables.mono (checkTablesIn_sub htin)) hro hca hcsF)
            have hfn_def : T.Defined host f.name := defined_of_lowerFn_gen hl hc_inf
            rcases List.mem_cons.mp hp with rfl | htl
            · exact ⟨f, List.mem_cons_self, rfl, hfn_def, hfn_spec⟩
            · have hext' : ∀ q ∈ (f.sig, b) :: extCallees,
                  T.FnSpecRo host ro q.1.1 (Γ q.1.1 q.1.2.1 q.1.2.2) q.2 nX := by
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hqm
                · exact hfn_spec
                · exact hext q hqm
              have hext_eq' : ∀ q₁ ∈ (f.sig, b) :: extCallees, ∀ q₂ ∈ (f.sig, b) :: extCallees,
                  q₁.1.1 = q₂.1.1 → q₁.2 = q₂.2 := by
                intro q₁ hq₁ q₂ hq₂ hnm
                rcases List.mem_cons.mp hq₁ with rfl | hm₁ <;>
                  rcases List.mem_cons.mp hq₂ with rfl | hm₂
                · rfl
                · exact absurd (hnm ▸ List.mem_cons_self) (hext_disj q₂ hm₂)
                · exact absurd (hnm.symm ▸ List.mem_cons_self) (hext_disj q₁ hm₁)
                · exact hext_eq q₁ hm₁ q₂ hm₂ hnm
              have hext_disj' : ∀ q ∈ (f.sig, b) :: extCallees, q.1.1 ∉ fs.map Fn.name := by
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hqm
                · exact hfsnd'.1
                · intro hm; exact hext_disj q hqm (List.mem_cons_of_mem _ hm)
              obtain ⟨f', hf', hnm, hdef, hsp⟩ :=
                compileGenDirectAux_sound ctx host ro Γ Ψ exits nX hexits htables hro hca hcs
                  hrest hcs_inf hu hfsnd'.2
                  (fun g hg => hfns g (List.mem_cons_of_mem _ hg))
                  hext' hext_eq' hext_disj' p htl
              exact ⟨f', List.mem_cons_of_mem _ hf', hnm, hdef, hsp⟩

/-- **Stratified direct soundness theorem** for `compileModuleGenDirectAux`: each function `f` in
a callee-first list `fs` may invoke BOTH external callbacks `Ψ_ext` AND any earlier function in
`fs` (or `extCallees`) whose compiled stack bound is `≤ ctx.indBudget`, in ONE single pass! -/
theorem compileGenDirectAux_sound_stratified {T : Target} [PostPairOkGen T]
    (ctx : CompileCtx) (host : T.mach.Host) (ro : RoState) (Γ : Env) (Ψ_ext : CodeSpecEnv)
    (exits : List Sym) (nX : Nat)
    (hindFit : ctx.indBudget + T.frame.raBytes ≤ 2 ^ 64)
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host ctx.tables)
    (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcsExt : T.CodeSpecOk host ro Ψ_ext ctx.indBudget nX) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints} {extCallees : List (SigEntry × Nat)}
      {code : List T.Directive} {bounds : List (Sym × Nat)} {k₀ : Nat},
      compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes extCallees exits nX fs hints =
        .ok (code, bounds) →
      code.IsInfixAt (T.mach.prog host) k₀ → T.LabelsUnique host →
      (fs.map Fn.name).Nodup →
      (∀ pre f post, fs = pre ++ f :: post →
        f.Wf ∧
        ∀ xs m P E, Γ f.name f.as f.rs xs m P E →
          Func.wpRoInd ro Γ
            (codeSpecOfBounds ro Γ ctx.indBudget
              ((pre.zipWith (fun g b => (g.sig, b))
                (bounds.take pre.length |>.map Prod.snd)).reverse ++ extCallees) Ψ_ext)
            f.body xs m P E) →
      (∀ p ∈ extCallees, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX) →
      (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) →
      (∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) →
      ∀ p ∈ bounds, ∃ f ∈ fs, p.1 = f.name ∧ T.Defined host p.1 ∧
        T.FnSpecGen host (some ro) (T.mach.labelAddr host p.1) (Γ f.name f.as f.rs) p.2 nX
  | [], [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, hp => by
    dsimp only [compileModuleGenDirectAux] at hcm; cases hcm; cases hp
  | [], _ :: _, _, _, _, _, hcm, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, _ => by
    dsimp only [compileModuleGenDirectAux] at hcm; cases hcm
  | f :: fs, hint :: hints, extCallees, _, _, _, hcm, hc, hu, hfsnd, hfns,
      hext, hext_eq, hext_disj, p, hp => by
    have hfsnd' := List.nodup_cons.mp hfsnd
    obtain ⟨hfwf, hfwp⟩ := hfns [] f fs rfl
    simp only [List.length_nil, List.take_zero, List.map_nil, List.zipWith_nil_left,
      List.reverse_nil, List.nil_append] at hfwp
    dsimp only [compileModuleGenDirectAux] at hcm
    split at hcm; · cases hcm
    split at hcm; · cases hcm
    cases htin : checkTablesIn f.tables ctx.tables with
    | false => simp [htin] at hcm
    | true =>
      simp only [htin, ↓reduceIte] at hcm
      cases hl : Rega.lowerFn T.toIsa hint f.ext f f.tables with
      | error _ => simp [hl] at hcm
      | ok c =>
        cases hchk : checkAndBoundExtGen T.toIsa T.frame.raBytes exits nX ctx.indBudget
            extCallees hint f.ext f.tables with
        | none => simp [hl, hchk] at hcm
        | some b =>
          simp only [hl, hchk] at hcm
          cases hrest : compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes
              ((f.sig, b) :: extCallees) exits nX fs hints with
          | error _ => simp [hrest] at hcm
          | ok res =>
            rcases res with ⟨cs, bs⟩
            simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at hcm
            rcases hcm with ⟨rfl, rfl⟩
            obtain ⟨hc_inf, hcs_inf⟩ := List.IsInfixAt.append hc
            obtain ⟨hfr, hn, hcal_b, hex_b, hind_b⟩ := checkAndBoundExtGen_spec hchk
            let bound : Sym → Nat := fun g =>
              match extCallees.find? (fun q => q.1.1 == g) with | some q => q.2 | none => 0
            have hcal : ∀ g as bs', (g, as, bs') ∈ f.ext.callees →
                T.FnSpecRo host ro g (Γ g as bs') (bound g) nX ∧
                Rega.effFrame T.toIsa hint f.ext f.tables + T.frame.raBytes + bound g ≤ b := by
              intro g as bs' hg
              obtain ⟨bg, hlk, hle⟩ := hcal_b (g, as, bs') hg
              have hmem := lookupBound_mem hlk
              have hbd_eq : bound g = bg := by
                dsimp only [bound]
                cases hfnd : extCallees.find? (fun q => q.1.1 == g) with
                | none => have hnot := List.find?_eq_none.mp hfnd _ hmem; simp at hnot
                | some q =>
                  exact hext_eq q (List.mem_of_find?_eq_some hfnd) _ hmem
                    (beq_iff_eq.mp (find?_pred (p := fun q : SigEntry × Nat => q.1.1 == g) hfnd))
              rw [hbd_eq]; exact ⟨hext _ hmem, hle⟩
            have hex : ∀ g ∈ f.ext.exits, T.Defined host g ∧ nX ≤ b :=
              fun g hg => let ⟨hgm, hle⟩ := hex_b g hg; ⟨hexits g hgm, hle⟩
            have hcsF : f.ext.hasCallInd = true →
                T.CodeSpecOk host ro (codeSpecOfBounds ro Γ ctx.indBudget extCallees Ψ_ext)
                  ctx.indBudget nX ∧
                Rega.effFrame T.toIsa hint f.ext f.tables + T.frame.raBytes + ctx.indBudget ≤ b :=
              fun hci => ⟨codeSpecOk_of_bounds hindFit hca hcsExt hext, hind_b hci⟩
            have hfn_spec : T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
                (Γ f.name f.as f.rs) b nX :=
              Target.FnSpecGen.of_spec hfwp
                (PostPairOkGen.lowerFn_gen_correct host hint f.ext f.tables ro f Γ
                  (codeSpecOfBounds ro Γ ctx.indBudget extCallees Ψ_ext) b nX
                  ctx.indBudget bound hfwf hl hc_inf hu hfr hn hcal hex
                  (htables.mono (checkTablesIn_sub htin)) hro hca hcsF)
            have hfn_def : T.Defined host f.name := defined_of_lowerFn_gen hl hc_inf
            rcases List.mem_cons.mp hp with rfl | htl
            · exact ⟨f, List.mem_cons_self, rfl, hfn_def, hfn_spec⟩
            · have hext' : ∀ q ∈ (f.sig, b) :: extCallees,
                  T.FnSpecRo host ro q.1.1 (Γ q.1.1 q.1.2.1 q.1.2.2) q.2 nX := by
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hqm
                · exact hfn_spec
                · exact hext q hqm
              have hext_eq' : ∀ q₁ ∈ (f.sig, b) :: extCallees, ∀ q₂ ∈ (f.sig, b) :: extCallees,
                  q₁.1.1 = q₂.1.1 → q₁.2 = q₂.2 := by
                intro q₁ hq₁ q₂ hq₂ hnm
                rcases List.mem_cons.mp hq₁ with rfl | hm₁ <;>
                  rcases List.mem_cons.mp hq₂ with rfl | hm₂
                · rfl
                · exact absurd (hnm ▸ List.mem_cons_self) (hext_disj q₂ hm₂)
                · exact absurd (hnm.symm ▸ List.mem_cons_self) (hext_disj q₁ hm₁)
                · exact hext_eq q₁ hm₁ q₂ hm₂ hnm
              have hext_disj' : ∀ q ∈ (f.sig, b) :: extCallees, q.1.1 ∉ fs.map Fn.name := by
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hqm
                · exact hfsnd'.1
                · intro hm; exact hext_disj q hqm (List.mem_cons_of_mem _ hm)
              have hfns' : ∀ pre g post, fs = pre ++ g :: post →
                  g.Wf ∧ ∀ xs m P E, Γ g.name g.as g.rs xs m P E →
                    Func.wpRoInd ro Γ
                      (codeSpecOfBounds ro Γ ctx.indBudget
                        ((pre.zipWith (fun q bd => (q.sig, bd))
                          (bs.take pre.length |>.map Prod.snd)).reverse ++
                            ((f.sig, b) :: extCallees)) Ψ_ext)
                      g.body xs m P E := by
                intro pre g post hsp
                have hsp' : f :: fs = (f :: pre) ++ g :: post := by simp [hsp]
                obtain ⟨hgwf, hgwp⟩ := hfns (f :: pre) g post hsp'
                refine ⟨hgwf, fun xs m P E hΓg => ?_⟩
                simpa [List.length_cons, List.take_succ_cons, List.map_cons,
                  List.zipWith_cons_cons, List.reverse_cons, List.append_assoc] using
                  hgwp xs m P E hΓg
              obtain ⟨f', hf', hnm, hdef, hsp⟩ :=
                compileGenDirectAux_sound_stratified ctx host ro Γ Ψ_ext exits nX hindFit
                  hexits htables hro hca hcsExt hrest hcs_inf hu hfsnd'.2 hfns'
                  hext' hext_eq' hext_disj' p htl
              exact ⟨f', List.mem_cons_of_mem _ hf', hnm, hdef, hsp⟩

/-- Top-level direct soundness theorem for `compileModuleGen` (at `ctx.runMid = false`): extracts
both `Target.FnSpecGen` for every compiled function and `emitTables` infix placement. -/
theorem compileGen_sound {T : Target} [PostPairOkGen T]
    (ctx : CompileCtx) (hdirect : ctx.runMid = false)
    (host : T.mach.Host) (lt : LegalTarget) (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (exits : List Sym) (nX : Nat)
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host ctx.tables)
    (hro : T.RoAddrOk host ro) (hca : T.CodeAddrOk host ro)
    (hcs : ctx.caps.allowCallInd = true → T.CodeSpecOk host ro Ψ ctx.indBudget nX)
    {fs : List Fn} {hints : List T.toIsa.Hints} {extCallees : List (SigEntry × Nat)}
    {code : List T.Directive} {bounds : List (Sym × Nat)} {k₀ : Nat}
    (hcm : compileModuleGen ctx T.toIsa lt T.frame.raBytes extCallees exits nX fs hints =
      .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfsnd : (fs.map Fn.name).Nodup)
    (hfns : ∀ f ∈ fs, f.Wf ∧
      ∀ xs m P E, Γ f.name f.as f.rs xs m P E → Func.wpRoInd ro Γ Ψ f.body xs m P E)
    (hext : ∀ p ∈ extCallees, T.FnSpecRo host ro p.1.1 (Γ p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_eq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) :
    ∀ p ∈ bounds, ∃ f ∈ fs, p.1 = f.name ∧ T.Defined host p.1 ∧
      T.FnSpecGen host (some ro) (T.mach.labelAddr host p.1) (Γ f.name f.as f.rs) p.2 nX := by
  dsimp only [compileModuleGen, compileModuleGenAux] at hcm
  rw [hdirect] at hcm; simp only [Bool.false_eq_true, ↓reduceIte] at hcm
  cases haux : compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes extCallees exits nX
      fs hints with
  | error _ => rw [haux] at hcm; cases hcm
  | ok res =>
    rcases res with ⟨cs, bs⟩
    rw [haux] at hcm
    cases hts : ctx.tables with
    | nil =>
      simp only [hts, Except.ok.injEq, Prod.mk.injEq] at hcm
      rcases hcm with ⟨rfl, rfl⟩
      exact compileGenDirectAux_sound ctx host ro Γ Ψ exits nX hexits htables hro hca hcs
        haux hc hu hfsnd hfns hext hext_eq hext_disj
    | cons _ _ =>
      simp only [hts, Except.ok.injEq, Prod.mk.injEq] at hcm
      rcases hcm with ⟨rfl, rfl⟩
      obtain ⟨hcs_inf, _⟩ := List.IsInfixAt.append hc
      exact compileGenDirectAux_sound ctx host ro Γ Ψ exits nX hexits htables hro hca hcs
        haux hcs_inf hu hfsnd hfns hext hext_eq hext_disj

/-! ## 5. Unified Compiled Chunks & Multi-Chunk Linking (`CompiledGen`, `ChunkGen`) -/

/-- A verified compiled generalized module chunk before appending trailing trampoline tables. -/
structure CompiledGen (T : Target) (ctx : CompileCtx) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (fns : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat) where
  fnCode : List T.Directive
  bounds : List (Sym × Nat)
  direct_eq : compileModuleGenDirectAux ctx T.toIsa T.frame.raBytes extCallees exits nX
    fns hints = .ok (fnCode, bounds)
  bounds_le : ∀ p ∈ bounds, p.2 ≤ maxBound

namespace CompiledGen

/-- Full emitted directive stream (`fnCode`, plus `emitTables` when `ctx.tables` is non-empty). -/
@[expose] def code {T : Target} {ctx : CompileCtx} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {fns : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledGen T ctx extCallees exits nX fns hints maxBound) : List T.Directive :=
  match ctx.tables with
  | [] => M.fnCode
  | ts => M.fnCode ++ emitTables T.toIsa ts

/-- Look up the verified stack bound for function `nm`. -/
@[expose] def bound {T : Target} {ctx : CompileCtx} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {fns : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledGen T ctx extCallees exits nX fns hints maxBound) (nm : Sym) : Nat :=
  (lookupFnBound M.bounds nm).getD 0

theorem bound_le_max {T : Target} {ctx : CompileCtx} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {fns : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledGen T ctx extCallees exits nX fns hints maxBound) (nm : Sym) :
    M.bound nm ≤ maxBound := by
  dsimp only [CompiledGen.bound]
  cases h : lookupFnBound M.bounds nm with
  | none => exact Nat.zero_le _
  | some b => exact M.bounds_le (nm, b) (lookupFnBound_mem h)

theorem tables_infix {T : Target} {ctx : CompileCtx} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {fns : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}
    (M : CompiledGen T ctx extCallees exits nX fns hints maxBound)
    {prog : List T.Directive} {k₀ : Nat} (hc : M.code.IsInfixAt prog k₀) :
    (emitTables T.toIsa ctx.tables).IsInfixAt prog (k₀ + M.fnCode.length) := by
  dsimp only [CompiledGen.code] at hc
  cases hts : ctx.tables with
  | nil =>
    dsimp only [emitTables, List.flatMap_nil]
    exact ⟨prog.drop (k₀ + M.fnCode.length), by simp⟩
  | cons _ _ =>
    rw [hts] at hc
    exact (List.IsInfixAt.append hc).2

end CompiledGen

/-- Single compiled chunk in a generalized multi-chunk pipeline (covering both acyclic chunks
and budget-checked SCC chunks). -/
inductive ChunkGen (T : Target) (lt : LegalTarget) (ctx : CompileCtx)
    (exits : List Sym) (nX : Nat) : Type 1 where
  | acyc
      (extCallees : List (SigEntry × Nat))
      (fns : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat)
      (compiled : CompiledGen T ctx extCallees exits nX fns hints maxBound)
  | recBudgetSCC
      (extCallees : List (SigEntry × Nat))
      (bfs : List BudgetFn) (hints : List T.toIsa.Hints) (maxBound : Nat)
      (exportBounds : List (Sym × Nat))
      (chunk : BudgetRecChunkTables T lt ctx.tables extCallees exits nX bfs hints
        maxBound exportBounds)

namespace ChunkGen

/-- Function list owned by a `ChunkGen`. -/
@[expose] def fns {T : Target} {lt : LegalTarget} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} : ChunkGen T lt ctx exits nX → List Fn
  | .acyc _ fs _ _ _ => fs
  | .recBudgetSCC _ bfs _ _ _ _ => bfs.map BudgetFn.toFn

/-- Emitted function code owned by a `ChunkGen` (before trailing module tables). -/
@[expose] def fnCode {T : Target} {lt : LegalTarget} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} : ChunkGen T lt ctx exits nX → List T.Directive
  | .acyc _ _ _ _ c => c.fnCode
  | .recBudgetSCC _ _ _ _ _ c => c.code

/-- Stack bounds owned by a `ChunkGen`. -/
@[expose] def bounds {T : Target} {lt : LegalTarget} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} : ChunkGen T lt ctx exits nX → List (Sym × Nat)
  | .acyc _ _ _ _ c => c.bounds
  | .recBudgetSCC _ bfs _ maxBound expB _ =>
    bfs.map (fun bf => (bf.toFn.name, budgetBound expB maxBound bf.toFn.name))

/-- Stack-bound ceiling of a `ChunkGen`. -/
@[expose] def maxBound {T : Target} {lt : LegalTarget} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} : ChunkGen T lt ctx exits nX → Nat
  | .acyc _ _ _ mb _ => mb
  | .recBudgetSCC _ _ _ mb _ _ => mb

end ChunkGen

/-- Concatenate function lists across generalized chunks. -/
@[expose] def chunksGenFns {T : Target} {lt : LegalTarget} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} (cs : List (ChunkGen T lt ctx exits nX)) : List Fn :=
  cs.flatMap ChunkGen.fns

/-- Concatenate function code streams across generalized chunks. -/
@[expose] def chunksGenFnCode {T : Target} {lt : LegalTarget} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} (cs : List (ChunkGen T lt ctx exits nX)) : List T.Directive :=
  cs.flatMap ChunkGen.fnCode

/-- Concatenate stack-bound lists across generalized chunks. -/
@[expose] def chunksGenBounds {T : Target} {lt : LegalTarget} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} (cs : List (ChunkGen T lt ctx exits nX)) : List (Sym × Nat) :=
  cs.flatMap ChunkGen.bounds

/-- Maximum stack bound across generalized chunks. -/
@[expose] def chunksGenMaxBound {T : Target} {lt : LegalTarget} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} (cs : List (ChunkGen T lt ctx exits nX)) : Nat :=
  cs.foldl (fun acc c => Nat.max acc c.maxBound) 0

/-- Single-chunk direct compilation wrapper for `CompiledGen`. -/
structure CompiledChunkGen (T : Target) (ctx : CompileCtx) (exits : List Sym) (nX : Nat) where
  extCallees : List (SigEntry × Nat)
  fns : List Fn
  hints : List T.toIsa.Hints
  maxBound : Nat
  compiled : CompiledGen T ctx extCallees exits nX fns hints maxBound

/-- Check that a list of direct `CompiledChunkGen`s threads `extCallees` consistently. -/
@[expose] def checkLinkListGenAux {T : Target} {ctx : CompileCtx} {exits : List Sym} {nX : Nat} :
    List (SigEntry × Nat) → List (CompiledChunkGen T ctx exits nX) → Bool
  | _, [] => true
  | curExt, c :: rest =>
    decide (c.extCallees = curExt) &&
      let nextExt :=
        (c.fns.zipWith (fun f p => (f.sig, p.2)) c.compiled.bounds).reverse ++ curExt
      checkLinkListGenAux nextExt rest

/-- Decidable check that `chunks` thread `extCallees` cleanly from `ext₀` with unique names. -/
@[expose] def checkLinkListGen {T : Target} {ctx : CompileCtx} {exits : List Sym} {nX : Nat}
    (ext₀ : List (SigEntry × Nat)) (chunks : List (CompiledChunkGen T ctx exits nX)) : Bool :=
  let allNames := chunks.flatMap (fun c => c.fns.map Fn.name)
  let tblNames := ctx.tables.map CallTable.name
  allNames.all fnNameOk &&
  exits.all fnNameOk &&
  tblNames.all fnNameOk &&
  stringsNodup (allNames ++ exits ++ tblNames) &&
  checkLinkListGenAux ext₀ chunks

theorem compileModuleGenDirectAux_append {ctx : CompileCtx} {I : Isa} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} :
    ∀ {extCallees : List (SigEntry × Nat)} {fs₁ fs₂ : List Fn} {hs₁ hs₂ : List I.Hints}
      {c₁ c₂ : List I.Directive} {b₁ b₂ : List (Sym × Nat)},
      compileModuleGenDirectAux ctx I raBytes extCallees exits nX fs₁ hs₁ = .ok (c₁, b₁) →
      compileModuleGenDirectAux ctx I raBytes
        ((fs₁.zipWith (fun f p => (f.sig, p.2)) b₁).reverse ++ extCallees)
        exits nX fs₂ hs₂ = .ok (c₂, b₂) →
      compileModuleGenDirectAux ctx I raBytes extCallees exits nX (fs₁ ++ fs₂) (hs₁ ++ hs₂) =
        .ok (c₁ ++ c₂, b₁ ++ b₂)
  | _, [], _, [], _, _, _, _, _, h₁, h₂ => by
    dsimp only [compileModuleGenDirectAux] at h₁; cases h₁
    simpa using h₂
  | _, [], _, _ :: _, _, _, _, _, _, h₁, _
  | _, _ :: _, _, [], _, _, _, _, _, h₁, _ => by
    dsimp only [compileModuleGenDirectAux] at h₁; cases h₁
  | extCallees, f :: fs₁, fs₂, h :: hs₁, hs₂, _, c₂, _, b₂, h₁, h₂ => by
    simp only [List.cons_append]
    dsimp only [compileModuleGenDirectAux] at h₁ ⊢
    split at h₁; · cases h₁
    rename_i hci
    simp only [hci]
    split at h₁; · cases h₁
    rename_i htb
    simp only [htb]
    cases htin : checkTablesIn f.tables ctx.tables with
    | false => simp [htin] at h₁
    | true =>
      simp only [htin, ↓reduceIte] at h₁ ⊢
      cases hl : Rega.lowerFn I h f.ext f f.tables with
      | error _ => simp [hl] at h₁
      | ok c =>
        cases hcb : checkAndBoundExtGen I raBytes exits nX ctx.indBudget extCallees
            h f.ext f.tables with
        | none => simp [hl, hcb] at h₁
        | some b =>
          simp only [hl, hcb] at h₁ ⊢
          cases hrest : compileModuleGenDirectAux ctx I raBytes ((f.sig, b) :: extCallees)
              exits nX fs₁ hs₁ with
          | error _ => simp [hrest] at h₁
          | ok res =>
            rcases res with ⟨cs₁, bs₁⟩
            simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at h₁
            rcases h₁ with ⟨rfl, rfl⟩
            have h₂' : compileModuleGenDirectAux ctx I raBytes
                ((fs₁.zipWith (fun g p => (g.sig, p.2)) bs₁).reverse ++
                  ((f.sig, b) :: extCallees))
                exits nX fs₂ hs₂ = .ok (c₂, b₂) := by
              simpa [List.zipWith_cons_cons, List.reverse_cons, List.append_assoc] using h₂
            rw [compileModuleGenDirectAux_append hrest h₂']
            simp [List.append_assoc]

private theorem foldl_max_mono {T : Target} {ctx : CompileCtx} {exits : List Sym} {nX : Nat} :
    ∀ (xs : List (CompiledChunkGen T ctx exits nX)) (a b : Nat),
      a ≤ b → xs.foldl (fun acc x => Nat.max acc x.maxBound) a ≤
        xs.foldl (fun acc x => Nat.max acc x.maxBound) b
  | [], _, _, h => h
  | _ :: xs, _, _, h =>
    foldl_max_mono xs _ _
      (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

private theorem foldl_max_init {T : Target} {ctx : CompileCtx} {exits : List Sym} {nX : Nat} :
    ∀ (xs : List (CompiledChunkGen T ctx exits nX)) (a : Nat),
      a ≤ xs.foldl (fun acc x => Nat.max acc x.maxBound) a
  | [], _ => Nat.le_refl _
  | x :: xs, a => Nat.le_trans (Nat.le_max_left a x.maxBound) (foldl_max_init xs _)

theorem checkLinkListGenAux_cons_split {T : Target} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} {ext₀ : List (SigEntry × Nat)}
    {c : CompiledChunkGen T ctx exits nX} {rest : List (CompiledChunkGen T ctx exits nX)}
    (hc : checkLinkListGenAux ext₀ (c :: rest) = true) :
    c.extCallees = ext₀ ∧
      checkLinkListGenAux
        ((c.fns.zipWith (fun f p => (f.sig, p.2)) c.compiled.bounds).reverse ++ ext₀)
        rest = true := by
  dsimp only [checkLinkListGenAux] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc

theorem linkCompiledListGen_bounds_le {T : Target} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} {c : CompiledChunkGen T ctx exits nX}
    {rest : List (CompiledChunkGen T ctx exits nX)} {b₁ b₂ : List (Sym × Nat)}
    (h₁ : ∀ p ∈ b₁, p.2 ≤ c.maxBound)
    (h₂ : ∀ p ∈ b₂, p.2 ≤ rest.foldl (fun acc x => Nat.max acc x.maxBound) 0) :
    ∀ p ∈ b₁ ++ b₂,
      p.2 ≤ (c :: rest).foldl (fun acc x => Nat.max acc x.maxBound) 0 := by
  intro p hp
  simp only [List.foldl_cons, Nat.zero_max]
  rcases List.mem_append.mp hp with hp₁ | hp₂
  · exact Nat.le_trans (h₁ p hp₁) (foldl_max_init rest c.maxBound)
  · exact Nat.le_trans (h₂ p hp₂) (foldl_max_mono rest 0 c.maxBound (Nat.zero_le _))

/-- Link a validated list of `CompiledChunkGen`s into a single `CompiledGen` with zero
recompilation. -/
@[expose] def linkCompiledListGen {T : Target} {ctx : CompileCtx}
    {exits : List Sym} {nX : Nat} :
    (ext₀ : List (SigEntry × Nat)) →
    (chunks : List (CompiledChunkGen T ctx exits nX)) →
    checkLinkListGenAux ext₀ chunks = true →
    CompiledGen T ctx ext₀ exits nX
      (chunks.flatMap (·.fns))
      (chunks.flatMap (·.hints))
      (chunks.foldl (fun acc c => Nat.max acc c.maxBound) 0) :=
  fun ext₀ chunks =>
    match chunks with
    | [] => fun _ =>
      { fnCode := [], bounds := [], direct_eq := rfl, bounds_le := fun _ hm => nomatch hm }
    | c :: rest => fun hc =>
      let hc' := checkLinkListGenAux_cons_split hc
      let tail := linkCompiledListGen
        ((c.fns.zipWith (fun f p => (f.sig, p.2)) c.compiled.bounds).reverse ++ ext₀)
        rest hc'.2
      { fnCode := c.compiled.fnCode ++ tail.fnCode
        bounds := c.compiled.bounds ++ tail.bounds
        direct_eq := compileModuleGenDirectAux_append (hc'.1 ▸ c.compiled.direct_eq) tail.direct_eq
        bounds_le := linkCompiledListGen_bounds_le c.compiled.bounds_le tail.bounds_le }

end LeanQbe.T
