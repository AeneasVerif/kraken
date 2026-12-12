/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main

/-!
# Unified Generalized Compiler Driver (`LeanQbe.T.MainGen`)

Pure, architecture-independent (`0` `Amd64`/`Arm64`, `0` `*Lemmas*`, `0` `Live`/`Spill`/
`MainHints`) unified compiler driver collapsing the `Plain × Tables × Ro × CallInd × Stack`
combinatorial forks onto a single `CompileCtx` / `compileModuleGen` entry point while leaving
legacy `Main.compileModule` / `Main.compileModuleTables` and all `LeanQbe/Claims/*` untouched:

* `CompileCaps` & `CompileCtx`: capability and context descriptor (`allowTables`, `allowCallInd`,
  `allowStack`, `tables`, `roSyms`, `fnAddrSyms`, `indBudget`, `runMid`, `cfg?`).
* `checkAndBoundExtGen`: unified stack-bound checker incorporating `indBudget` whenever
  `ext.hasCallInd = true` (reduces definitionally to `checkAndBoundExtTables` when
  `ext.hasCallInd = false`).
* `compileModuleGenDirectAux`, `compileModuleGenAux`, `compileModuleGen`: unified module driver
  supporting both direct SLRO + `fnAddr` + `callInd` + `tables` + `stackalloc` lowering
  (`runMid := false`) and full legacy mid-end pipelines (`runMid := true`).
* `PostPairOkGen`: unified post-lowering soundness contract parameterized over
  `Target.FnSpecGen` (subsuming `PostPairOk`, `PostPairOkTables`, and SLRO/`callInd`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. Capabilities & Unified Compilation Context -/

/-- Boolean feature gates for `compileModuleGen`. -/
structure CompileCaps where
  allowTables  : Bool := false
  allowCallInd : Bool := false
  allowStack   : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Unified compilation context for `compileModuleGen`, parameterizing feature gates, declared
call tables, `.rodata` / function-address symbol lists, uniform indirect-call stack headroom
`indBudget`, and optional mid-end pass execution (`runMid`, `cfg?`). -/
structure CompileCtx where
  caps       : CompileCaps := {}
  tables     : List CallTable := []
  roSyms     : List Sym := []
  fnAddrSyms : List Sym := []
  indBudget  : Nat := 0
  runMid     : Bool := false
  cfg?       : Option OptConfig := none
  deriving Inhabited

namespace CompileCtx

/-- Legacy `compileModule` mode (`runMid := true`, no tables, no `callInd`, default `earlyOpt`). -/
@[expose] def legacy : CompileCtx :=
  { runMid := true }

/-- Legacy `compileModuleWithCfg` mode. -/
@[expose] def legacyWithCfg (cfg : OptConfig) : CompileCtx :=
  { runMid := true, cfg? := some cfg }

/-- Legacy `compileModuleTables` mode (`runMid := true`, `allowTables := true`). -/
@[expose] def tablesOnly (tables : List CallTable) : CompileCtx :=
  { caps := { allowTables := true }, tables, runMid := true }

/-- Legacy `compileModuleWithCfgTables` mode. -/
@[expose] def tablesWithCfg (cfg : OptConfig) (tables : List CallTable) : CompileCtx :=
  { caps := { allowTables := true }, tables, runMid := true, cfg? := some cfg }

/-- Direct SLRO + `fnAddr` + `callInd` (+ optional `tables`) mode (`runMid := false`). -/
@[expose] def roInd (tables : List CallTable := []) (roSyms : List Sym := [])
    (fnAddrSyms : List Sym := []) (indBudget : Nat := 0) : CompileCtx :=
  { caps := { allowTables := !tables.isEmpty, allowCallInd := true }
    tables, roSyms, fnAddrSyms, indBudget, runMid := false }

end CompileCtx

/-! ## 2. Unified Stack-Bound Checker (`checkAndBoundExtGen`) -/

/-- Unified stack-frame and callee-bound checker accounting for `fnTables` in `Rega.effFrame`
and uniform indirect-call stack headroom `indBudget` whenever `ext.hasCallInd = true`. -/
@[expose] def checkAndBoundExtGen (I : Isa) (raBytes : Nat) (exits : List Sym) (nX : Nat)
    (indBudget : Nat) (bounds : List (SigEntry × Nat)) (h : I.Hints) (ext : Rega.Ext)
    (fnTables : List CallTable) : Option Nat :=
  let eff := Rega.effFrame I h ext fnTables
  match calleesBound eff raBytes bounds ext.callees with
  | none => none
  | some n₁ =>
    if ext.exits.all (fun g => exits.contains g) then
      let n₂ := if ext.exits.isEmpty then n₁ else Nat.max n₁ nX
      let n := if ext.hasCallInd then Nat.max n₂ (eff + raBytes + indBudget) else n₂
      if Nat.ble (n + raBytes) (2 ^ 64) then some n else none
    else none

/-- Stack-argument sibling of `checkAndBoundExtGen` incorporating `k_in` incoming 8-byte stack
argument slots (`n + raBytes + 8 * k_in ≤ 2 ^ 64`). -/
@[expose] def checkAndBoundExtGenStack (I : Isa) (raBytes : Nat) (exits : List Sym) (nX : Nat)
    (indBudget : Nat) (bounds : List (SigEntry × Nat)) (h : I.Hints) (ext : Rega.Ext)
    (fnTables : List CallTable) (k_in : Nat := 0) : Option Nat :=
  let eff := Rega.effFrameStack I h ext fnTables k_in
  match calleesBound eff raBytes bounds ext.callees with
  | none => none
  | some n₁ =>
    if ext.exits.all (fun g => exits.contains g) then
      let n₂ := if ext.exits.isEmpty then n₁ else Nat.max n₁ nX
      let n := if ext.hasCallInd then Nat.max n₂ (eff + raBytes + indBudget) else n₂
      if Nat.ble (n + raBytes + 8 * k_in) (2 ^ 64) then some n else none
    else none

/-! ## 3. Unified Module Driver (`compileModuleGenAux`, `compileModuleGen`) -/

/-- Direct SLRO + `.roAddr` + `.fnAddr` + `.callTable` + `.callInd` + `.stackalloc` lowering
driver (`ctx.runMid = false`), before emitting any trailing trampoline tables. -/
@[expose] def compileModuleGenDirectAux (ctx : CompileCtx) (I : Isa) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat) :
    List Fn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    let ext := f.ext
    let ftbls := f.tables
    if !ctx.caps.allowCallInd && ext.hasCallInd then
      .error s!"{f.name}: indirect call disabled in CompileCtx"
    else if !ctx.caps.allowTables && !ftbls.isEmpty then
      .error s!"{f.name}: call tables disabled in CompileCtx"
    else if checkTablesIn ftbls ctx.tables then
      match Rega.lowerFn I h ext f ftbls,
            checkAndBoundExtGen I raBytes exits nX ctx.indBudget extCallees h ext ftbls with
      | .ok c, some b =>
        match compileModuleGenDirectAux ctx I raBytes ((f.sig, b) :: extCallees)
            exits nX fs hs with
        | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
        | .error e => .error e
      | .error e, _ => .error s!"{f.name}: {e}"
      | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
    else
      .error s!"{f.name}: undeclared call table"
  | _, _ => .error "compileModuleGen: fn/hints length mismatch"

/-- Per-chunk function-list lowering helper for `compileModuleGen` (before appending
`emitTables I ctx.tables`). Routes `ctx.runMid = true` directly to the legacy mid-end drivers
and `ctx.runMid = false` to `compileModuleGenDirectAux`. -/
@[expose] def compileModuleGenAux (ctx : CompileCtx) (I : Isa) (lt : LegalTarget)
    (raBytes : Nat) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fs : List Fn) (hs : List I.Hints) :
    Except String (List I.Directive × List (Sym × Nat)) :=
  if ctx.runMid then
    if ctx.caps.allowTables then
      match ctx.cfg? with
      | none => compileModuleTablesAux I lt raBytes extCallees exits nX ctx.tables fs hs
      | some cfg =>
        compileModuleWithCfgTablesAux cfg I lt raBytes extCallees exits nX ctx.tables fs hs
    else
      match ctx.cfg? with
      | none => compileModule I lt raBytes extCallees exits nX fs hs
      | some cfg => compileModuleWithCfg cfg I lt raBytes extCallees exits nX fs hs
  else
    compileModuleGenDirectAux ctx I raBytes extCallees exits nX fs hs

/-- Unified acyclic module compiler supporting `Plain`, `Tables`, `Ro`, `fnAddr`, `callInd`, and
`stackalloc`. Appends `emitTables I ctx.tables` only when `ctx.tables` is non-empty so legacy
zero-table calls incur zero `++ []` overhead. -/
@[expose] def compileModuleGen (ctx : CompileCtx) (I : Isa) (lt : LegalTarget)
    (raBytes : Nat) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fs : List Fn) (hs : List I.Hints) :
    Except String (List I.Directive × List (Sym × Nat)) :=
  match compileModuleGenAux ctx I lt raBytes extCallees exits nX fs hs with
  | .ok (cs, bs) =>
    match ctx.tables with
    | [] => .ok (cs, bs)
    | ts => .ok (cs ++ emitTables I ts, bs)
  | .error e => .error e

/-- Decidable kernel-reducible validity checker for a `compileModuleGen` result, verifying
`fnNameOk`, disjointness of function/exit/table labels, `progSmall`, and stack-bound ceiling. -/
@[expose] def checkCompileGenResult {D : Type} (label : Sym → D) (progSmall : List D → Bool)
    (res : Except String (List D × List (Sym × Nat)))
    (fnNames exits : List Sym) (tables : List CallTable) (maxBound : Nat) : Bool :=
  match res with
  | .error _ => false
  | .ok (code, bounds) =>
    let tblNames := tables.map CallTable.name
    let prog := code ++ exits.map label
    fnNames.all fnNameOk &&
    exits.all fnNameOk &&
    tblNames.all fnNameOk &&
    stringsNodup (fnNames ++ exits ++ tblNames) &&
    progSmall prog &&
    bounds.all (fun p => Nat.ble p.2 maxBound) &&
    fnNames.all (fun nm => (lookupFnBound bounds nm).isSome)

/-! ## 4. Unified Post-Lowering Soundness Contract (`PostPairOkGen`) -/

/-- Target-generic generalized soundness contract for `Isa.postPair?`, lifting
`Rega.lowerFn_gen_correct` (`.roAddr`, `.fnAddr`, `.callTable`, `.callInd`, `.stackalloc`)
through `T.toIsa.postPair` to `Target.FnSpecGen`. -/
class PostPairOkGen (T : Target) : Prop where
  label_mem : ∀ (ds : List T.Directive) (l : Sym),
    T.frame.label l ∈ ds → T.frame.label l ∈ T.toIsa.postPair ds
  lowerFn_gen_correct :
    ∀ (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext)
      (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv)
      (n nX indBound : Nat) (bound : Sym → Nat) {origCode : List T.Directive} {k₀ : Nat},
      f.Wf → Rega.lowerFn T.toIsa hints E f tables = .ok origCode →
      (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀ →
      T.LabelsUnique host → Rega.effFrame T.toIsa hints E tables ≤ n →
      n + T.frame.raBytes ≤ 2 ^ 64 →
      (∀ g as bs, (g, as, bs) ∈ E.callees →
        T.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
          Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n) →
      (∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) →
      T.TablesOk host tables → T.RoAddrOk host ro → T.CodeAddrOk host ro →
      (E.hasCallInd = true →
        T.CodeSpecOk host ro Ψ indBound nX ∧
          Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + indBound ≤ n) →
      T.FnSpecGen host (some ro) (T.mach.labelAddr host f.name)
        (Func.specRoInd ro Γ Ψ f.body) n nX

end LeanQbe.T
