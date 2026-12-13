/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Scc
public import LeanQbe.T.SccLemmas
public import LeanQbe.T.MainLinkScc

/-!
# Automated Tarjan SCC → `BudgetFn` / `ChunkTables` Generator (`MainLinkSccAuto`)

Target-parameterized, `0`-`sorry`, `<= std3` automation bridging `LeanQbe.T.Scc.sccOrder` to
`LeanQbe.T.MainLinkScc` (`BudgetFn`, `BudgetModule`, `ChunkTables`, `linkChunksTables_fnSpec`):
* **Tarjan SCC Condensation & Partitioning:** runs `sccOrder M.fns` in callees-first topological
  order, classifies non-self-recursive singleton SCCs as `.acyc` and multi-node or self-recursive
  SCCs as `.recScc`, and provides `collectModuleTables` and `sccOrderModule`.
* **Automated Tight `BudgetFn` / `BudgetModule` Computation:** computes exact per-function
  `maxFrame := Rega.effFrame I h ext ftbls + raBytes + extraFrame` and tight/conservative
  `minEntry` covering all earlier-SCC/external callees and declared exits (`nX`), proves
  `computeBudgetFnTables_checkAndBound`, and provides `autoBudgetModuleTables` plus cross-target
  `mergeBudgetModules` for shared dual-architecture `BudgetModule`s.
* **Constructive Verified `ChunkTables` Linking:** `autoSccChunksTables` partitions a cyclic or
  mixed acyclic+cyclic `Module` directly into `List (ChunkTables T lt tables M.exits nX)` (using
  `ChunkTables.acyc` for singleton acyclic SCCs and `ChunkTables.recBudgetSCC` for cyclic SCCs),
  proves all structural linking invariants (`autoSccChunksTables_sound`), and links cleanly via
  `linkChunksTables_fnSpec`, `linkChunksTables_fnSpec_linked`, and `linkChunksTables_fnSpec_host`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open LeanQbe.T.LinkRec

/-! ## 1. Tarjan SCC Classification, Table Collection, & Hint Lookup -/

/-- Deduplicated union of all `.callTable` declarations referenced by `fns` after `midTables lt`. -/
@[expose] def collectModuleTables (lt : LegalTarget) (fns : List Fn) : List CallTable :=
  fns.foldl (fun acc f => (f.midTables lt).tables.foldl (fun a t => addCallTable t a) acc) []

/-- `true` iff `scc` is a singleton `[f]` whose body does not syntactically call `f.sig`. -/
@[expose] def isSingletonAcyclic : List Fn → Bool
  | [f] => !(f.callees.any (SigEntry.beq f.sig))
  | _ => false

/-- Classification of a single Tarjan SCC into an acyclic singleton or a cyclic/recursive SCC. -/
inductive SccKind : Type 1 where
  | acyc (fn : Fn)
  | recScc (fns : List Fn)

/-- Underlying function list of an `SccKind`. -/
@[expose] def SccKind.fns : SccKind → List Fn
  | .acyc f => [f]
  | .recScc fs => fs

/-- `true` iff this SCC was classified as a singleton acyclic chunk. -/
@[expose] def SccKind.isAcyc : SccKind → Bool
  | .acyc _ => true
  | .recScc _ => false

/-- Classify a Tarjan SCC `scc` into `.acyc f` (non-self-recursive singleton) or `.recScc scc`. -/
@[expose] def classifyScc : List Fn → SccKind
  | [f] => if !(f.callees.any (SigEntry.beq f.sig)) then .acyc f else .recScc [f]
  | fs => .recScc fs

theorem classifyScc_fns (scc : List Fn) : (classifyScc scc).fns = scc := by
  cases scc with
  | nil => rfl
  | cons f rest =>
    cases rest with
    | nil =>
      dsimp only [classifyScc]
      cases !(f.callees.any (SigEntry.beq f.sig)) <;> rfl
    | cons _ _ => rfl

/-- Partition `M.fns` via Tarjan `sccOrder` into callees-first `.acyc` / `.recScc` entries. -/
@[expose] def partitionSccs (M : Module) : List SccKind :=
  (sccOrder M.fns).map classifyScc

/-- Reorder `M.fns` into callees-first Tarjan SCC condensation order, preserving metadata. -/
@[expose] def sccOrderModule (M : Module) : Module :=
  { M with fns := (sccOrder M.fns).flatten }

/-- Look up precomputed per-function hints by symbol name, falling back to `defaultHint`. -/
@[expose] def lookupHintByName {I : Isa} (defaultHint : I.Hints) :
    List (Sym × I.Hints) → Sym → I.Hints
  | [], _ => defaultHint
  | (nm, h) :: rest, target =>
    if nm == target then h else lookupHintByName defaultHint rest target

/-- Build a name-keyed `Fn → I.Hints` lookup from zipped `(fns, hints)` lists (invariant under
Tarjan `sccOrder` reordering of `fns`). -/
@[expose] def hintsOfZipped {I : Isa} (fns : List Fn) (hints : List I.Hints)
    (defaultHint : I.Hints) : Fn → I.Hints :=
  let tbl := (fns.zip hints).map fun (f, h) => (f.name, h)
  fun f => lookupHintByName defaultHint tbl f.name

/-- Extract the `.ok` payload of an `Except` given `e.isOk = true`. -/
@[expose] def exceptGetOk {ε : Type} {α : Type _} : (e : Except ε α) → e.isOk = true → α
  | .ok a, _ => a
  | .error _, h => nomatch h

theorem exceptGetOk_eq {ε : Type} {α : Type _} (e : Except ε α) (h : e.isOk = true) :
    e = .ok (exceptGetOk e h) := by
  cases e with
  | ok a => rfl
  | error _ => cases h

/-! ## 2. Tight `BudgetFn` / `BudgetModule` Calculation & Soundness -/

/-- Configuration for automated `BudgetFn` and `ChunkTables.recBudgetSCC` synthesis. -/
structure AutoBudgetCfg where
  /-- Maximum stack budget cap for each `.recBudgetSCC` chunk (default `8192`). -/
  sccMaxBound : Nat := 8192
  /-- Optional per-function export bounds overriding `sccMaxBound` inside `.recBudgetSCC`. -/
  exportBounds : List (Sym × Nat) := []
  /-- Optional extra stack headroom added to exact `effFrame + raBytes` (default `0`). -/
  extraFrame : Nat := 0
  /-- Optional extra entry headroom added to tight `minEntry` (default `0`). -/
  extraMinEntry : Nat := 0
  deriving Inhabited

/-- Compute the tight minimum entry stack headroom required by a function with frame `F` and return
address cost `raBytes` to invoke all non-SCC callees in `gs` given `extCallees`. -/
@[expose] def tightExtMinEntry (F raBytes : Nat) (recSigs : List SigEntry)
    (extCallees : List (SigEntry × Nat)) : List SigEntry → Option Nat
  | [] => some (F + raBytes)
  | g :: gs =>
    if recSigs.any (SigEntry.beq g) then
      tightExtMinEntry F raBytes recSigs extCallees gs
    else
      match lookupBound extCallees g, tightExtMinEntry F raBytes recSigs extCallees gs with
      | some bg, some rest => some (Nat.max (F + raBytes + bg) rest)
      | _, _ => none

theorem tightExtMinEntry_ge_frame {F raBytes : Nat} {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} :
    ∀ {gs : List SigEntry} {n : Nat},
      tightExtMinEntry F raBytes recSigs extCallees gs = some n → F + raBytes ≤ n
  | [], _, h => by
    simp only [tightExtMinEntry, Option.some.injEq] at h; omega
  | g :: gs, _, h => by
    dsimp only [tightExtMinEntry] at h
    split at h
    · exact tightExtMinEntry_ge_frame h
    · cases hlk : lookupBound extCallees g with
      | none => simp [hlk] at h
      | some bg =>
        cases hrest : tightExtMinEntry F raBytes recSigs extCallees gs with
        | none => simp [hlk, hrest] at h
        | some r =>
          simp only [hlk, hrest, Option.some.injEq] at h
          subst h
          exact Nat.le_trans (tightExtMinEntry_ge_frame hrest) (Nat.le_max_right _ _)

theorem tightExtMinEntry_checkBudgetCallees {F raBytes : Nat} {recSigs : List SigEntry}
    {extCallees : List (SigEntry × Nat)} :
    ∀ {gs : List SigEntry} {n minEntry : Nat},
      tightExtMinEntry F raBytes recSigs extCallees gs = some n → n ≤ minEntry →
      checkBudgetCallees F raBytes minEntry recSigs extCallees gs = true
  | [], _, _, _, _ => rfl
  | g :: gs, n, minEntry, h, hle => by
    dsimp only [tightExtMinEntry] at h
    dsimp only [checkBudgetCallees, List.all_cons]
    rw [Bool.and_eq_true]
    split at h
    · rename_i hrec
      simp only [hrec, ↓reduceIte, true_and]
      exact tightExtMinEntry_checkBudgetCallees h hle
    · rename_i hnot
      have hf : recSigs.any (SigEntry.beq g) = false := Bool.eq_false_iff.mpr hnot
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      cases hlk : lookupBound extCallees g with
      | none => simp [hlk] at h
      | some bg =>
        cases hrest : tightExtMinEntry F raBytes recSigs extCallees gs with
        | none => simp [hlk, hrest] at h
        | some r =>
          simp only [hlk, hrest, Option.some.injEq] at h
          subst h
          exact ⟨Nat.ble_eq.mpr (Nat.le_trans (Nat.le_max_left _ _) hle),
            tightExtMinEntry_checkBudgetCallees hrest (Nat.le_trans (Nat.le_max_right _ _) hle)⟩

/-- Compute a tight `BudgetFn` for `f` inside an SCC with signatures `recSigs` and external callee
bounds `extCallees`, using `Rega.effFrame I (hintsOf f) mf.ext mf.tables + raBytes` for `maxFrame`
and the tight non-SCC callee/exit bound (`+ cfg.extraMinEntry`) for `minEntry`. -/
@[expose] def computeBudgetFnTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (hintsOf : Fn → I.Hints) (cfg : AutoBudgetCfg) (f : Fn) : Except String BudgetFn :=
  let mf := f.midTables lt
  let ext := mf.ext
  let ftbls := mf.tables
  let h := hintsOf f
  let F := Rega.effFrame I h ext ftbls
  if !ext.exits.all (fun g => exits.contains g) then
    .error s!"{f.name}: undeclared exit in recursive SCC"
  else
    match tightExtMinEntry F raBytes recSigs extCallees ext.callees with
    | none => .error s!"{f.name}: unknown external callee in recursive SCC"
    | some n₁ =>
      let maxFrame := F + raBytes + cfg.extraFrame
      let baseMin := if ext.exits.isEmpty then n₁ else Nat.max n₁ nX
      let minEntry := Nat.max maxFrame baseMin + cfg.extraMinEntry
      .ok { toFn := f, maxFrame, minEntry }

theorem computeBudgetFnTables_spec {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {hintsOf : Fn → I.Hints} {cfg : AutoBudgetCfg} {f : Fn} {bfn : BudgetFn}
    (hcomp : computeBudgetFnTables I lt raBytes recSigs extCallees exits nX hintsOf cfg f =
      .ok bfn) :
    bfn.toFn = f ∧
    bfn.maxFrame = Rega.effFrame I (hintsOf f) (f.midTables lt).ext (f.midTables lt).tables +
      raBytes + cfg.extraFrame ∧
    bfn.maxFrame ≤ bfn.minEntry ∧
    checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX (hintsOf f)
      (f.midTables lt).ext (f.midTables lt).tables bfn = true := by
  dsimp only [computeBudgetFnTables] at hcomp
  split at hcomp
  · cases hcomp
  · rename_i hexNot
    have hexAll : ((f.midTables lt).ext.exits.all fun g => exits.contains g) = true := by
      cases hb : ((f.midTables lt).ext.exits.all fun g => exits.contains g) with
      | true => rfl
      | false => rw [hb] at hexNot; exact absurd rfl hexNot
    cases hmin : tightExtMinEntry
        (Rega.effFrame I (hintsOf f) (f.midTables lt).ext (f.midTables lt).tables)
        raBytes recSigs extCallees (f.midTables lt).ext.callees with
    | none => simp [hmin] at hcomp
    | some n₁ =>
      simp only [hmin, Except.ok.injEq] at hcomp
      subst hcomp
      refine ⟨rfl, rfl, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _), ?_⟩
      dsimp only [checkAndBoundBudgetRecExtTables]
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨Nat.ble_eq.mpr (Nat.le_add_right _ _), ?_⟩, hexAll⟩, ?_⟩
      · refine tightExtMinEntry_checkBudgetCallees hmin ?_
        have hbase : n₁ ≤
            if (f.midTables lt).ext.exits.isEmpty = true then n₁ else Nat.max n₁ nX := by
          split
          · exact Nat.le_refl _
          · exact Nat.le_max_left _ _
        exact Nat.le_trans hbase (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))
      · cases he : (f.midTables lt).ext.exits.isEmpty
        · simp only [Bool.false_or, Nat.ble_eq, Bool.false_eq_true, ↓reduceIte]
          exact Nat.le_trans (Nat.le_max_right n₁ nX)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _))
        · simp

/-- Compute tight `BudgetFn` entries for every function in `scc`. -/
@[expose] def computeSccBudgetsTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (hintsOf : Fn → I.Hints) (cfg : AutoBudgetCfg) : List Fn → Except String (List BudgetFn)
  | [] => .ok []
  | f :: fs =>
    match computeBudgetFnTables I lt raBytes recSigs extCallees exits nX hintsOf cfg f with
    | .error e => .error e
    | .ok bfn =>
      match computeSccBudgetsTables I lt raBytes recSigs extCallees exits nX hintsOf cfg fs with
      | .error e => .error e
      | .ok rest => .ok (bfn :: rest)

theorem computeSccBudgetsTables_spec {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {hintsOf : Fn → I.Hints} {cfg : AutoBudgetCfg} :
    ∀ {scc : List Fn} {bfs : List BudgetFn},
      computeSccBudgetsTables I lt raBytes recSigs extCallees exits nX hintsOf cfg scc = .ok bfs →
      bfs.map BudgetFn.toFn = scc ∧
      (∀ bfn ∈ bfs,
        bfn.maxFrame = Rega.effFrame I (hintsOf bfn.toFn) (bfn.toFn.midTables lt).ext
          (bfn.toFn.midTables lt).tables + raBytes + cfg.extraFrame ∧
        bfn.maxFrame ≤ bfn.minEntry ∧
        checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX
          (hintsOf bfn.toFn) (bfn.toFn.midTables lt).ext (bfn.toFn.midTables lt).tables bfn = true)
  | [], _, h => by
    dsimp only [computeSccBudgetsTables] at h
    simp only [Except.ok.injEq] at h; subst h
    exact ⟨rfl, fun _ hm => nomatch hm⟩
  | f :: fs, _, h => by
    dsimp only [computeSccBudgetsTables] at h
    cases hb : computeBudgetFnTables I lt raBytes recSigs extCallees exits nX hintsOf cfg f with
    | error _ => simp [hb] at h
    | ok bfn =>
      simp only [hb] at h
      cases hrest : computeSccBudgetsTables I lt raBytes recSigs extCallees exits nX
          hintsOf cfg fs with
      | error _ => simp [hrest] at h
      | ok rest =>
        simp only [hrest, Except.ok.injEq] at h; subst h
        obtain ⟨hto, hmf, hle, hchk⟩ := computeBudgetFnTables_spec hb
        obtain ⟨ihMap, ihChk⟩ := computeSccBudgetsTables_spec hrest
        refine ⟨by simp [hto, ihMap], fun b hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact ⟨by rwa [hto], hle, by rwa [hto]⟩
        · exact ihChk b htl

/-- Compute tight `BudgetFn` annotations and updated external-callee accumulator for one SCC. -/
@[expose] def autoBudgetOneScc (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (exits : List Sym) (nX : Nat) (hintsOf : Fn → I.Hints) (cfg : AutoBudgetCfg)
    (acc : List (SigEntry × Nat)) (scc : List Fn) :
    Except String (List BudgetFn × List (SigEntry × Nat)) :=
  match scc with
  | [f] =>
    if !(f.callees.any (SigEntry.beq f.sig)) then
      let h := hintsOf f
      let mf := Fn.midFromEarlyWithTables lt h.crossData f.earlyOpt
      let F := Rega.effFrame I h mf.ext mf.tables
      match checkAndBoundExtTables I raBytes exits nX acc h mf.ext mf.tables with
      | none => .error s!"{f.name}: acyclic callee/exit budget check failed"
      | some b =>
        let maxFrame := F + raBytes + cfg.extraFrame
        let minEntry := Nat.max maxFrame b + cfg.extraMinEntry
        let bfn : BudgetFn := { toFn := f, maxFrame, minEntry }
        .ok ([bfn], ((f.name, lt.legalSig f.as, lt.legalSig f.rs), b) :: acc)
    else
      let recSigs := [(f.name, lt.legalSig f.as, lt.legalSig f.rs)]
      match computeSccBudgetsTables I lt raBytes recSigs acc exits nX hintsOf cfg [f] with
      | .error e => .error e
      | .ok bfs =>
        .ok (bfs, ((f.name, lt.legalSig f.as, lt.legalSig f.rs),
          budgetBound cfg.exportBounds cfg.sccMaxBound f.name) :: acc)
  | _ =>
    let recSigs := scc.map fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)
    match computeSccBudgetsTables I lt raBytes recSigs acc exits nX hintsOf cfg scc with
    | .error e => .error e
    | .ok bfs =>
      let sccBounds := recSigs.map fun s => (s, budgetBound cfg.exportBounds cfg.sccMaxBound s.1)
      .ok (bfs, sccBounds.reverse ++ acc)

private theorem autoBudgetOneScc_map_toFn {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {hintsOf : Fn → I.Hints} {cfg : AutoBudgetCfg}
    {acc acc' : List (SigEntry × Nat)} {scc : List Fn} {bfs : List BudgetFn}
    (h : autoBudgetOneScc I lt raBytes exits nX hintsOf cfg acc scc = .ok (bfs, acc')) :
    bfs.map BudgetFn.toFn = scc := by
  dsimp only [autoBudgetOneScc] at h
  split at h
  · split at h
    · split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl
    · split at h
      · cases h
      · rename_i bfs0 hcs
        simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        exact (computeSccBudgetsTables_spec hcs).1
  · split at h
    · cases h
    · rename_i bfs0 hcs
      simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
      exact (computeSccBudgetsTables_spec hcs).1

/-- Walk callees-first Tarjan SCCs computing tight `BudgetFn` annotations for both singleton acyclic
SCCs and cyclic/self-recursive SCCs. -/
@[expose] def autoBudgetModuleAux (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (exits : List Sym) (nX : Nat) (hintsOf : Fn → I.Hints) (cfg : AutoBudgetCfg) :
    List (SigEntry × Nat) → List (List Fn) → Except String (List BudgetFn)
  | _, [] => .ok []
  | acc, scc :: rest =>
    match autoBudgetOneScc I lt raBytes exits nX hintsOf cfg acc scc with
    | .error e => .error e
    | .ok (bfs, acc') =>
      match autoBudgetModuleAux I lt raBytes exits nX hintsOf cfg acc' rest with
      | .error e => .error e
      | .ok restBfs => .ok (bfs ++ restBfs)

theorem autoBudgetModuleAux_map_toFn {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {hintsOf : Fn → I.Hints} {cfg : AutoBudgetCfg} :
    ∀ {acc : List (SigEntry × Nat)} {sccs : List (List Fn)} {bfs : List BudgetFn},
      autoBudgetModuleAux I lt raBytes exits nX hintsOf cfg acc sccs = .ok bfs →
      bfs.map BudgetFn.toFn = sccs.flatten
  | _, [], _, h => by
    dsimp only [autoBudgetModuleAux] at h
    simp only [Except.ok.injEq] at h; subst h; rfl
  | acc, scc :: rest, _, h => by
    dsimp only [autoBudgetModuleAux] at h
    cases h1 : autoBudgetOneScc I lt raBytes exits nX hintsOf cfg acc scc with
    | error _ => simp [h1] at h
    | ok p =>
      rcases p with ⟨b0, acc'⟩
      simp only [h1] at h
      cases hr : autoBudgetModuleAux I lt raBytes exits nX hintsOf cfg acc' rest with
      | error _ => simp [hr] at h
      | ok br =>
        simp only [hr, Except.ok.injEq] at h; subst h
        rw [List.map_append, autoBudgetOneScc_map_toFn h1, autoBudgetModuleAux_map_toFn hr]
        rfl

/-- Automatically condense `M` via Tarjan `sccOrder` and compute tight `BudgetFn` annotations for
all functions, returning a `BudgetModule` ordered callees-first (ready for
`compile_linked_budget_scc_tables!` or `MainLinkScc`). -/
@[expose] def autoBudgetModuleTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (hintsOf : Fn → I.Hints) (M : Module) (ext₀ : List (SigEntry × Nat) := []) (nX : Nat := 0)
    (cfg : AutoBudgetCfg := {}) : Except String BudgetModule :=
  let sccs := sccOrder M.fns
  match autoBudgetModuleAux I lt raBytes M.exits nX hintsOf cfg ext₀ sccs with
  | .error e => .error e
  | .ok bfs => .ok { fns := bfs, externs := M.externs, exits := M.exits, rodata := M.rodata }

theorem autoBudgetModuleTables_toModule {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {hintsOf : Fn → I.Hints} {M : Module} {ext₀ : List (SigEntry × Nat)} {nX : Nat}
    {cfg : AutoBudgetCfg} {bm : BudgetModule}
    (h : autoBudgetModuleTables I lt raBytes hintsOf M ext₀ nX cfg = .ok bm) :
    bm.toModule = sccOrderModule M := by
  dsimp only [autoBudgetModuleTables] at h
  cases haux : autoBudgetModuleAux I lt raBytes M.exits nX hintsOf cfg ext₀ (sccOrder M.fns) with
  | error _ => simp [haux] at h
  | ok bfs =>
    simp only [haux, Except.ok.injEq] at h; subst h
    cases M
    simp [BudgetModule.toModule, sccOrderModule, autoBudgetModuleAux_map_toFn haux]

/-- Pointwise merge of two `BudgetFn` lists over identical function names taking `Nat.max` of
`maxFrame` and `minEntry` (useful for synthesizing a shared dual-architecture `BudgetModule`). -/
@[expose] def mergeBudgetFnLists :
    List BudgetFn → List BudgetFn → Except String (List BudgetFn)
  | [], [] => .ok []
  | b₁ :: xs, b₂ :: ys =>
    if b₁.toFn.name != b₂.toFn.name then
      .error s!"mergeBudgetModules: function mismatch ({b₁.toFn.name} vs {b₂.toFn.name})"
    else
      match mergeBudgetFnLists xs ys with
      | .error e => .error e
      | .ok rest =>
        .ok ({ toFn := b₁.toFn, maxFrame := Nat.max b₁.maxFrame b₂.maxFrame,
               minEntry := Nat.max b₁.minEntry b₂.minEntry } :: rest)
  | _, _ => .error "mergeBudgetModules: function list length mismatch"

/-- Merge two target-specific `BudgetModule`s (e.g. x86-64 and AArch64) into a single conservative
cross-architecture `BudgetModule` taking pointwise `Nat.max` on `maxFrame` and `minEntry`. -/
@[expose] def mergeBudgetModules (bm₁ bm₂ : BudgetModule) : Except String BudgetModule :=
  match mergeBudgetFnLists bm₁.fns bm₂.fns with
  | .error e => .error e
  | .ok fns => .ok { bm₁ with fns }

theorem mergeBudgetFnLists_map_toFn :
    ∀ {xs ys out : List BudgetFn},
      mergeBudgetFnLists xs ys = .ok out → out.map BudgetFn.toFn = xs.map BudgetFn.toFn
  | [], [], _, h => by
    dsimp only [mergeBudgetFnLists] at h; simp only [Except.ok.injEq] at h; subst h; rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by dsimp only [mergeBudgetFnLists] at h; cases h
  | b₁ :: xs, b₂ :: ys, _, h => by
    dsimp only [mergeBudgetFnLists] at h
    split at h
    · cases h
    · cases hr : mergeBudgetFnLists xs ys with
      | error _ => simp [hr] at h
      | ok rest =>
        simp only [hr, Except.ok.injEq] at h; subst h
        simp [mergeBudgetFnLists_map_toFn hr]

theorem mergeBudgetModules_toModule {bm₁ bm₂ out : BudgetModule}
    (h : mergeBudgetModules bm₁ bm₂ = .ok out) : out.toModule = bm₁.toModule := by
  dsimp only [mergeBudgetModules] at h
  cases hm : mergeBudgetFnLists bm₁.fns bm₂.fns with
  | error _ => simp [hm] at h
  | ok fns =>
    simp only [hm, Except.ok.injEq] at h; subst h
    simp [BudgetModule.toModule, mergeBudgetFnLists_map_toFn hm]

/-! ## 3. Constructive Verified `ChunkTables` Generation (`autoSccChunksTables`) -/

private theorem extListBeq_refl : ∀ xs : List (SigEntry × Nat), extListBeq xs xs = true
  | [] => rfl
  | (s, b) :: xs => by
    simp [extListBeq, sigEntryNatBeq, SigEntry.beq_iff_eq, extListBeq_refl xs]

private theorem checkExtCompat_refl (xs : List (SigEntry × Nat)) :
    checkExtCompat xs xs = true := by
  simp [checkExtCompat, extListBeq_refl]

private theorem mem_of_nthOpt {α : Type 1} :
    ∀ {xs : List α} {i : Nat} {x : α}, nthOpt xs i = some x → x ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: xs, n + 1, _, h => List.mem_cons_of_mem _ (mem_of_nthOpt h)

/-- Every function in any SCC returned by `sccOrder fns` belongs to `fns`. -/
theorem mem_of_mem_sccOrder {fns : List Fn} {scc : List Fn} (hscc : scc ∈ sccOrder fns)
    {f : Fn} (hf : f ∈ scc) : f ∈ fns := by
  dsimp only [sccOrder] at hscc
  obtain ⟨is, _, his⟩ := List.mem_filterMap.mp hscc
  split at his
  · cases his
  · simp only [Option.some.injEq] at his
    subst his
    obtain ⟨idx, _, hnth⟩ := List.mem_filterMap.mp hf
    exact mem_of_nthOpt hnth

theorem mem_of_mem_sccOrder_flatten {fns : List Fn} {f : Fn} (hf : f ∈ (sccOrder fns).flatten) :
    f ∈ fns := by
  obtain ⟨scc, hscc, hfs⟩ := List.mem_flatten.mp hf
  exact mem_of_mem_sccOrder hscc hfs

/-- Construct a `CompiledChunkTables` (for `ChunkTables.acyc`) for a single acyclic function `f`,
using exact `b` from `compileModuleTablesAux` as `maxBound`. -/
@[expose] def buildAcycChunkTables (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (hintsOf : Fn → T.toIsa.Hints) (f : Fn) :
    Except String (CompiledChunkTables T lt tables exits nX) :=
  let h := hintsOf f
  match hcm : compileModuleTablesAux T.toIsa lt T.frame.raBytes extCallees exits nX tables
      [f] [h] with
  | .error e => .error e
  | .ok (code, bounds) =>
    match hb : bounds with
    | [(nm, b)] =>
      if hnm : nm = f.name then
        .ok {
          extCallees := extCallees
          fs := [f]
          hints := [h]
          maxBound := b
          code := code
          bounds := [(nm, b)]
          compileAux_eq := hb ▸ hcm
          bound_mem := by
            intro x hx
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
            subst hx; subst hnm
            simp [lookupFnBound]
          bound_le := by
            intro x
            dsimp only [lookupFnBound, List.find?]
            cases (nm == x) <;> simp
        }
      else .error s!"{f.name}: unexpected bound symbol {nm}"
    | _ => .error s!"{f.name}: unexpected bounds list for singleton acyclic SCC"

private theorem buildAcycChunkTables_props {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {f : Fn} {cc : CompiledChunkTables T lt tables exits nX}
    (h : buildAcycChunkTables T lt tables extCallees exits nX hintsOf f = .ok cc) :
    cc.fs = [f] ∧ cc.extCallees = extCallees ∧
      (∀ g ∈ cc.fs, (g.earlyOpt).body.supportsSourceTables lt = true) := by
  dsimp only [buildAcycChunkTables] at h
  split at h
  · cases h
  · split at h
    · split at h
      · simp only [Except.ok.injEq] at h; subst h
        exact ⟨rfl, rfl, CompiledChunkTables.supportsSourceTables _⟩
      · cases h
    · cases h

/-- Construct a `ChunkTables.recBudgetSCC` for a cyclic or self-recursive SCC `scc` using
automated tight `BudgetFn` synthesis via `computeSccBudgetsTables`. -/
@[expose] def buildRecSccChunkTables (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (hintsOf : Fn → T.toIsa.Hints) (cfg : AutoBudgetCfg) (scc : List Fn) :
    Except String (ChunkTables T lt tables exits nX) :=
  let recSigs := scc.map fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs)
  if _hsupp : scc.all (fun f => (f.earlyOpt).body.supportsSourceTables lt) = true then
    match computeSccBudgetsTables T.toIsa lt T.frame.raBytes recSigs extCallees exits nX
        hintsOf cfg scc with
    | .error e => .error e
    | .ok bfs =>
      if hdisj : !(extCallees.any (fun p =>
          (bfs.map (fun b => b.toFn.name)).any (fun nm => nm == p.1.1))) = true then
        if hmb : Nat.ble cfg.sccMaxBound (2 ^ 64) = true then
          if hra : Nat.ble (cfg.sccMaxBound + T.frame.raBytes) (2 ^ 64) = true then
            if hexp : cfg.exportBounds.all (fun p => Nat.ble p.2 cfg.sccMaxBound) = true then
              let hints := scc.map hintsOf
              match haux : compileModuleBudgetRecTablesAux T.toIsa lt T.frame.raBytes
                  (budgetRecSigsOf lt bfs) extCallees exits nX tables bfs hints with
              | .error e => .error e
              | .ok code =>
                let cbr : BudgetRecChunkTables T lt tables extCallees exits nX bfs hints
                    cfg.sccMaxBound cfg.exportBounds := {
                  code := code
                  compileAux_eq := haux
                  disj_ext := by
                    intro p hp hmem
                    have hfalse : extCallees.any (fun q =>
                        (bfs.map (fun b => b.toFn.name)).any (fun nm => nm == q.1.1)) = false :=
                      bool_not_eq_false hdisj
                    rw [List.any_eq_true.mpr
                      ⟨p, hp, List.any_eq_true.mpr ⟨p.1.1, hmem, by simp⟩⟩] at hfalse
                    cases hfalse
                  maxBound_le := Nat.le_of_ble_eq_true hmb
                  total_ra_le := Nat.le_of_ble_eq_true hra
                  exportBounds_le := hexp
                }
                .ok (.recBudgetSCC extCallees bfs hints cfg.sccMaxBound cfg.exportBounds cbr)
            else .error "autoScc: exportBounds entry exceeds sccMaxBound"
          else .error "autoScc: sccMaxBound + raBytes exceeds 2^64"
        else .error "autoScc: sccMaxBound exceeds 2^64"
      else .error "autoScc: external callee name collides with recursive SCC function"
  else .error "autoScc: unsupported source op for target in recursive SCC"

/-- Exact per-chunk shape and tight-budget invariant satisfied by every chunk synthesized by
`autoSccChunksTables`: singleton acyclic SCCs become `ChunkTables.acyc`, while multi-node or
self-recursive SCCs become `ChunkTables.recBudgetSCC` with tight `maxFrame = effFrame + raBytes +
cfg.extraFrame` and `maxFrame ≤ minEntry`. -/
@[expose] def ChunkMatchesAutoScc {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (hintsOf : Fn → T.toIsa.Hints) (cfg : AutoBudgetCfg)
    (c : ChunkTables T lt tables exits nX) (scc : List Fn) : Prop :=
  if isSingletonAcyclic scc then
    ∃ cc, c = .acyc cc ∧ cc.fs = scc
  else
    ∃ ext bfs hints cbr,
      c = .recBudgetSCC ext bfs hints cfg.sccMaxBound cfg.exportBounds cbr ∧
      bfs.map BudgetFn.toFn = scc ∧
      ∀ bfn ∈ bfs,
        bfn.maxFrame = Rega.effFrame T.toIsa (hintsOf bfn.toFn) (bfn.toFn.midTables lt).ext
          (bfn.toFn.midTables lt).tables + T.frame.raBytes + cfg.extraFrame ∧
        bfn.maxFrame ≤ bfn.minEntry

private theorem buildRecSccChunkTables_props {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} {scc : List Fn}
    {c : ChunkTables T lt tables exits nX}
    (h : buildRecSccChunkTables T lt tables extCallees exits nX hintsOf cfg scc = .ok c) :
    c.fns = scc ∧ c.extCallees = extCallees ∧
      (∀ g ∈ c.fns, (g.earlyOpt).body.supportsSourceTables lt = true) ∧
      ∃ bfs hints cbr,
        c = .recBudgetSCC extCallees bfs hints cfg.sccMaxBound cfg.exportBounds cbr ∧
        bfs.map BudgetFn.toFn = scc ∧
        ∀ bfn ∈ bfs,
          bfn.maxFrame = Rega.effFrame T.toIsa (hintsOf bfn.toFn) (bfn.toFn.midTables lt).ext
            (bfn.toFn.midTables lt).tables + T.frame.raBytes + cfg.extraFrame ∧
          bfn.maxFrame ≤ bfn.minEntry := by
  dsimp only [buildRecSccChunkTables] at h
  split at h
  · rename_i hsupp
    cases hbfs : computeSccBudgetsTables T.toIsa lt T.frame.raBytes
        (scc.map fun f => (f.name, lt.legalSig f.as, lt.legalSig f.rs))
        extCallees exits nX hintsOf cfg scc with
    | error _ => simp [hbfs] at h
    | ok bfs =>
      simp only [hbfs] at h
      split at h
      · split at h
        · split at h
          · split at h
            · split at h
              · cases h
              · simp only [Except.ok.injEq] at h; subst h
                obtain ⟨hf, htight⟩ := computeSccBudgetsTables_spec hbfs
                refine ⟨hf, rfl, fun g hg => ?_, bfs, scc.map hintsOf, _, rfl, hf, fun b hb =>
                  ⟨(htight b hb).1, (htight b hb).2.1⟩⟩
                rw [ChunkTables.fns, hf] at hg
                exact List.all_eq_true.mp hsupp g hg
            · cases h
          · cases h
        · cases h
      · cases h
  · cases h

/-- Build one `ChunkTables` for a single Tarjan SCC `scc` (`.acyc` for non-self-recursive
singletons, `.recBudgetSCC` for self-recursive or multi-node SCCs). -/
@[expose] def buildOneSccChunkTables (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (hintsOf : Fn → T.toIsa.Hints) (cfg : AutoBudgetCfg) (scc : List Fn) :
    Except String (ChunkTables T lt tables exits nX) :=
  match scc with
  | [f] =>
    if !(f.callees.any (SigEntry.beq f.sig)) then
      match buildAcycChunkTables T lt tables extCallees exits nX hintsOf f with
      | .ok cc => .ok (.acyc cc)
      | .error e => .error e
    else
      buildRecSccChunkTables T lt tables extCallees exits nX hintsOf cfg [f]
  | _ =>
    buildRecSccChunkTables T lt tables extCallees exits nX hintsOf cfg scc

private theorem buildOneSccChunkTables_props {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} {scc : List Fn}
    {c : ChunkTables T lt tables exits nX}
    (h : buildOneSccChunkTables T lt tables extCallees exits nX hintsOf cfg scc = .ok c) :
    c.fns = scc ∧ c.extCallees = extCallees ∧
      (∀ g ∈ c.fns, (g.earlyOpt).body.supportsSourceTables lt = true) ∧
      ChunkMatchesAutoScc hintsOf cfg c scc := by
  dsimp only [buildOneSccChunkTables] at h
  cases scc with
  | nil =>
    obtain ⟨hf, he, hs, bfs, hints, cbr, hceq, hmap, htight⟩ := buildRecSccChunkTables_props h
    exact ⟨hf, he, hs, by
      dsimp only [ChunkMatchesAutoScc, isSingletonAcyclic]
      exact ⟨extCallees, bfs, hints, cbr, hceq, hmap, htight⟩⟩
  | cons f tl =>
    cases tl with
    | cons g rest =>
      obtain ⟨hf, he, hs, bfs, hints, cbr, hceq, hmap, htight⟩ := buildRecSccChunkTables_props h
      exact ⟨hf, he, hs, by
        dsimp only [ChunkMatchesAutoScc, isSingletonAcyclic]
        exact ⟨extCallees, bfs, hints, cbr, hceq, hmap, htight⟩⟩
    | nil =>
      dsimp only at h
      split at h
      · rename_i hacyc
        split at h
        · rename_i cc hcc
          simp only [Except.ok.injEq] at h; subst h
          obtain ⟨hf, he, hs⟩ := buildAcycChunkTables_props hcc
          exact ⟨hf, he, hs, by
            dsimp only [ChunkMatchesAutoScc, isSingletonAcyclic]
            simp only [hacyc, ↓reduceIte]
            exact ⟨cc, rfl, hf⟩⟩
        · cases h
      · rename_i hcyc
        obtain ⟨hf, he, hs, bfs, hints, cbr, hceq, hmap, htight⟩ := buildRecSccChunkTables_props h
        exact ⟨hf, he, hs, by
          dsimp only [ChunkMatchesAutoScc, isSingletonAcyclic]
          simp only [hcyc]
          exact ⟨extCallees, bfs, hints, cbr, hceq, hmap, htight⟩⟩

/-- Build one `ChunkTables` per SCC in `sccs`, partitioning non-self-recursive singletons into
`ChunkTables.acyc` and multi-node/self-recursive SCCs into `ChunkTables.recBudgetSCC`. -/
@[expose] def autoSccChunksTablesAux (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (exits : List Sym) (nX : Nat) (hintsOf : Fn → T.toIsa.Hints) (cfg : AutoBudgetCfg) :
    List (SigEntry × Nat) → List SigEntry → List (List Fn) →
    Except String (List (ChunkTables T lt tables exits nX))
  | _, _, [] => .ok []
  | acc, extSigs, scc :: rest =>
    match buildOneSccChunkTables T lt tables acc exits nX hintsOf cfg scc with
    | .error e => .error e
    | .ok c =>
      if c.callsOk extSigs then
        match autoSccChunksTablesAux T lt tables exits nX hintsOf cfg
            (c.sigBounds.reverse ++ acc) (c.fns.map Fn.sig ++ extSigs) rest with
        | .error e => .error e
        | .ok cs => .ok (c :: cs)
      else
        .error "autoScc: chunk callsOk check failed"

theorem autoSccChunksTablesAux_sound {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} :
    ∀ {acc : List (SigEntry × Nat)} {extSigs : List SigEntry} {sccs : List (List Fn)}
      {chunks : List (ChunkTables T lt tables exits nX)},
      autoSccChunksTablesAux T lt tables exits nX hintsOf cfg acc extSigs sccs = .ok chunks →
      sccChunksFnsTables chunks = sccs.flatten ∧
      checkSccChunksExtTables acc chunks = true ∧
      checkChunksCallsTables exits extSigs chunks = true ∧
      (∀ f ∈ sccChunksFnsTables chunks, (f.earlyOpt).body.supportsSourceTables lt = true) ∧
      chunks.map ChunkTables.fns = sccs ∧
      (∀ p ∈ chunks.zip sccs, ChunkMatchesAutoScc hintsOf cfg p.1 p.2)
  | _, _, [], _, h => by
    dsimp only [autoSccChunksTablesAux] at h
    simp only [Except.ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, (fun _ hm => nomatch hm), rfl, fun _ hm => nomatch hm⟩
  | acc, extSigs, scc :: rest, _, h => by
    dsimp only [autoSccChunksTablesAux] at h
    cases hc : buildOneSccChunkTables T lt tables acc exits nX hintsOf cfg scc with
    | error _ => simp [hc] at h
    | ok c =>
      simp only [hc] at h
      obtain ⟨hcfns, hcext, hcsupp, hcmatch⟩ := buildOneSccChunkTables_props hc
      split at h
      · rename_i hcalls
        cases hrest : autoSccChunksTablesAux T lt tables exits nX hintsOf cfg
            (c.sigBounds.reverse ++ acc) (c.fns.map Fn.sig ++ extSigs) rest with
        | error _ => simp [hrest] at h
        | ok cs =>
          simp only [hrest, Except.ok.injEq] at h; subst h
          obtain ⟨ihFns, ihExt, ihCalls, ihSupp, ihMap, ihMatch⟩ :=
            autoSccChunksTablesAux_sound hrest
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [sccChunksFnsTables, hcfns, ihFns]
          · dsimp only [checkSccChunksExtTables]
            rw [hcext, checkExtCompat_refl, ihExt]; rfl
          · dsimp only [checkChunksCallsTables]
            rw [hcalls, ihCalls]; rfl
          · intro f hf
            rcases List.mem_append.mp hf with hf1 | hf2
            · exact hcsupp f hf1
            · exact ihSupp f hf2
          · simp [hcfns, ihMap]
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | htl
            · exact hcmatch
            · exact ihMatch p htl
      · cases h

/-- End-to-end automated Tarjan SCC → `List (ChunkTables T lt tables M.exits nX)` generator.
Runs `sccOrder M.fns`, validates `M.checkNamesNodup` and `checkModuleSccOrder`, verifies
disjointness from `ext₀`, partitions singleton acyclic SCCs into `ChunkTables.acyc` and
multi-node/self-recursive SCCs into `ChunkTables.recBudgetSCC` with tight `BudgetFn`s, and checks
per-chunk call closure. -/
@[expose] def autoSccChunksTables (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (ext₀ : List (SigEntry × Nat)) (nX : Nat) (hintsOf : Fn → T.toIsa.Hints)
    (cfg : AutoBudgetCfg) (M : Module) :
    Except String (List (ChunkTables T lt tables M.exits nX)) :=
  let sccs := sccOrder M.fns
  let extSigs := M.externs.map Extern.sig
  let fnNames := sccs.flatten.map Fn.name
  if !M.checkNamesNodup then
    .error "autoScc: module names are not pairwise distinct"
  else if !checkModuleSccOrder M sccs then
    .error "autoScc: sccOrder failed checkModuleSccOrder (missing callee or bad partition)"
  else if ext₀.any (fun p => fnNames.any (fun nm => nm == p.1.1)) then
    .error "autoScc: external callee name collides with module function"
  else
    autoSccChunksTablesAux T lt tables M.exits nX hintsOf cfg ext₀ extSigs sccs

/-- Extract the chunk list from a successful `autoSccChunksTables` run. -/
@[expose] def autoSccChunksTablesGet (T : Target) (lt : LegalTarget) (tables : List CallTable)
    (ext₀ : List (SigEntry × Nat)) (nX : Nat) (hintsOf : Fn → T.toIsa.Hints)
    (cfg : AutoBudgetCfg) (M : Module)
    (hok : (autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M).isOk = true) :
    List (ChunkTables T lt tables M.exits nX) :=
  exceptGetOk (autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M) hok

theorem autoSccChunksTablesGet_eq {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {nX : Nat} {hintsOf : Fn → T.toIsa.Hints}
    {cfg : AutoBudgetCfg} {M : Module}
    (hok : (autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M).isOk = true) :
    autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M =
      .ok (autoSccChunksTablesGet T lt tables ext₀ nX hintsOf cfg M hok) :=
  exceptGetOk_eq _ hok

/-- Master soundness bundle for `autoSccChunksTables`: proves function coverage (exact set equality
with `M.fns`), `checkSccChunksExtTables`, `checkChunksCallsTables`, global name uniqueness,
`supportsSourceTables`, and external-callee disjointness. -/
theorem autoSccChunksTables_sound {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {nX : Nat} {hintsOf : Fn → T.toIsa.Hints}
    {cfg : AutoBudgetCfg} {M : Module}
    {chunks : List (ChunkTables T lt tables M.exits nX)}
    (hauto : autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M = .ok chunks) :
    sccChunksFnsTables chunks = (sccOrder M.fns).flatten ∧
    checkSccChunksExtTables ext₀ chunks = true ∧
    checkChunksCallsTables M.exits (M.externs.map Extern.sig) chunks = true ∧
    ((sccChunksFnsTables chunks).map Fn.name ++ (M.externs.map Extern.sig).map Prod.fst).Nodup ∧
    (∀ f ∈ sccChunksFnsTables chunks, (f.earlyOpt).body.supportsSourceTables lt = true) ∧
    (∀ p ∈ ext₀, p.1.1 ∉ (sccChunksFnsTables chunks).map Fn.name) ∧
    (∀ f, f ∈ sccChunksFnsTables chunks ↔ f ∈ M.fns) := by
  dsimp only [autoSccChunksTables] at hauto
  split at hauto; · cases hauto
  rename_i hndM_neg
  have hndM : M.checkNamesNodup = true := by cases h : M.checkNamesNodup <;> simp_all
  split at hauto; · cases hauto
  rename_i hmod_neg
  have hmod : checkModuleSccOrder M (sccOrder M.fns) = true := by
    cases h : checkModuleSccOrder M (sccOrder M.fns) <;> simp_all
  split at hauto; · cases hauto
  rename_i hdisj_neg
  have hdisj : ext₀.any (fun p =>
      ((sccOrder M.fns).flatten.map Fn.name).any (fun nm => nm == p.1.1)) = false :=
    Bool.eq_false_iff.mpr hdisj_neg
  obtain ⟨hfns, hext, hcalls, hsupp, _, _⟩ := autoSccChunksTablesAux_sound hauto
  dsimp only [checkModuleSccOrder] at hmod
  simp only [Bool.and_eq_true] at hmod
  have hnodup : ((sccChunksFnsTables chunks).map Fn.name ++
      (M.externs.map Extern.sig).map Prod.fst).Nodup := by
    rw [hfns]; exact checkSccOrder_nodup hmod.1.1
  have hdisjP : ∀ p ∈ ext₀, p.1.1 ∉ (sccChunksFnsTables chunks).map Fn.name := by
    intro p hp hmem
    rw [hfns] at hmem
    have ht : ext₀.any (fun q =>
        ((sccOrder M.fns).flatten.map Fn.name).any (fun nm => nm == q.1.1)) = true :=
      List.any_eq_true.mpr ⟨p, hp, List.any_eq_true.mpr ⟨p.1.1, hmem, by simp⟩⟩
    rw [ht] at hdisj; cases hdisj
  have hMnd : (M.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp (Module.namesNodup_of_checkNamesNodup hndM)).1
  have hmemIff : ∀ f, f ∈ sccChunksFnsTables chunks ↔ f ∈ M.fns := by
    intro f; rw [hfns]
    refine ⟨mem_of_mem_sccOrder_flatten, fun hfM => ?_⟩
    have hall := List.all_eq_true.mp hmod.2 f hfM
    obtain ⟨g, hgFlat, hsigEq⟩ := List.any_eq_true.mp hall
    have hsig : g.sig = f.sig := SigEntry.beq_iff_eq.mp hsigEq
    have hgM : g ∈ M.fns := mem_of_mem_sccOrder_flatten hgFlat
    have hgEq : g = f := fn_eq_of_mem_fns hMnd hgM hfM (congrArg Prod.fst hsig)
    exact hgEq ▸ hgFlat
  exact ⟨hfns, hext, hcalls, hnodup, hsupp, hdisjP, hmemIff⟩

theorem autoSccChunksTables_partition_tight {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {ext₀ : List (SigEntry × Nat)} {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} {M : Module}
    {chunks : List (ChunkTables T lt tables M.exits nX)}
    (hauto : autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M = .ok chunks) :
    chunks.map ChunkTables.fns = sccOrder M.fns ∧
    ∀ p ∈ chunks.zip (sccOrder M.fns), ChunkMatchesAutoScc hintsOf cfg p.1 p.2 := by
  dsimp only [autoSccChunksTables] at hauto
  split at hauto; · cases hauto
  split at hauto; · cases hauto
  split at hauto; · cases hauto
  obtain ⟨_, _, _, _, hmap, hmatch⟩ := autoSccChunksTablesAux_sound hauto
  exact ⟨hmap, hmatch⟩

/-! ## 4. End-to-End `linkChunksTables_fnSpec` Linking Theorems -/

/-- **General Host Linking (`linkChunksTables_fnSpec`):** any chunk list produced by
`autoSccChunksTables` links cleanly into any host `h` containing `sccChunksCodeTables chunks`
with unique labels and valid call tables, establishing `T.Defined` and `T.FnSpec` for every
function in every chunk. -/
theorem autoSccChunksTables_link_fnSpec {T : Target} [PostPairOkTables T] {lt : LegalTarget}
    {tables : List CallTable} {ext₀ : List (SigEntry × Nat)} {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} {M : Module}
    {chunks : List (ChunkTables T lt tables M.exits nX)}
    (hauto : autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M = .ok chunks)
    (h : T.mach.Host) (Γ₀ : Env) (k₀ : Nat)
    (hc : (sccChunksCodeTables chunks).IsInfixAt (T.mach.prog h) k₀)
    (hu : T.LabelsUnique h)
    (hwf : ∀ f ∈ M.fns, f.Wf)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec h p.1.1
        (legalEnv lt (Env.restrict Γ₀ (M.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ M.exits, T.Defined h g)
    (htables : T.TablesOk h tables) :
    ∀ c ∈ chunks, ∀ f ∈ c.fns, T.Defined h f.name ∧ T.FnSpec h f.name
      (legalEnv lt (Env.onlyFn f (semChunksTables (M.externs.map Extern.sig) Γ₀ chunks))
        f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (c.bound f.name) nX := by
  obtain ⟨_, hchkExt, hcalls, hnd, hsupp, hdisj, hmemIff⟩ := autoSccChunksTables_sound hauto
  exact linkChunksTables_fnSpec h ext₀ (M.externs.map Extern.sig) Γ₀ chunks k₀ hc hu
    hchkExt hcalls hnd (fun f hf => hwf f ((hmemIff f).mp hf)) hsupp
    hext hext_uniq hdisj hexits htables

/-- Module-indexed corollary of `autoSccChunksTables_link_fnSpec`: every `f ∈ M.fns` resides in
some chunk `c ∈ chunks` and satisfies `T.Defined` and `T.FnSpec` at `c.bound f.name`. -/
theorem autoSccChunksTables_link_fnSpec_mod {T : Target} [PostPairOkTables T] {lt : LegalTarget}
    {tables : List CallTable} {ext₀ : List (SigEntry × Nat)} {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} {M : Module}
    {chunks : List (ChunkTables T lt tables M.exits nX)}
    (hauto : autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M = .ok chunks)
    (h : T.mach.Host) (Γ₀ : Env) (k₀ : Nat)
    (hc : (sccChunksCodeTables chunks).IsInfixAt (T.mach.prog h) k₀)
    (hu : T.LabelsUnique h)
    (hwf : ∀ f ∈ M.fns, f.Wf)
    (hext : ∀ p ∈ ext₀,
      T.FnSpec h p.1.1
        (legalEnv lt (Env.restrict Γ₀ (M.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (hexits : ∀ g ∈ M.exits, T.Defined h g)
    (htables : T.TablesOk h tables)
    {f : Fn} (hf : f ∈ M.fns) :
    ∃ c ∈ chunks, f ∈ c.fns ∧ T.Defined h f.name ∧ T.FnSpec h f.name
      (legalEnv lt (Env.onlyFn f (semChunksTables (M.externs.map Extern.sig) Γ₀ chunks))
        f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (c.bound f.name) nX := by
  have hmem := (autoSccChunksTables_sound hauto).2.2.2.2.2.2 f |>.mpr hf
  obtain ⟨c, hcMem, hfc⟩ := chunkTablesOps.mem_chunk_of_mem_allFns hmem
  obtain ⟨hdef, hsp⟩ := autoSccChunksTables_link_fnSpec hauto h Γ₀ k₀ hc hu hwf
    hext hext_uniq hexits htables c hcMem f hfc
  exact ⟨c, hcMem, hfc, hdef, hsp⟩

/-- **Linked Host Theorem (`linkChunksTables_fnSpec_linked`):** links an automated SCC chunk list
into `sccTablesHost L tables ext₀ chunks hchk` for every `f ∈ M.fns`. -/
theorem autoSccChunksTables_link_linked {T : Target} [PostPairOkTables T] (L : TargetLayout T)
    {lt : LegalTarget} (tables : List CallTable) {ext₀ : List (SigEntry × Nat)} {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} {M : Module}
    {chunks : List (ChunkTables T lt tables M.exits nX)}
    (hauto : autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M = .ok chunks)
    (hchk : checkLinkSccListTables L tables ext₀ chunks = true)
    (hu : T.LabelsUnique (sccTablesHost L tables ext₀ chunks hchk))
    (Γ₀ : Env) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hext : ∀ p ∈ ext₀, T.FnSpec (sccTablesHost L tables ext₀ chunks hchk) p.1.1
      (legalEnv lt (Env.restrict Γ₀ (M.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (htables : T.TablesOk (sccTablesHost L tables ext₀ chunks hchk) tables)
    {f : Fn} (hf : f ∈ M.fns) :
    T.Defined (sccTablesHost L tables ext₀ chunks hchk) f.name ∧
    T.FnSpec (sccTablesHost L tables ext₀ chunks hchk) f.name
      (legalEnv lt (Env.onlyFn f (semChunksTables (M.externs.map Extern.sig) Γ₀ chunks))
        f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (sccBoundTables chunks f.name) nX := by
  obtain ⟨_, _, hcalls, hnd, hsupp, _, hmemIff⟩ := autoSccChunksTables_sound hauto
  have hndS := List.nodup_append.mp hnd
  have hmem := (hmemIff f).mpr hf
  obtain ⟨c, hcMem, hfc⟩ := chunkTablesOps.mem_chunk_of_mem_allFns hmem
  exact linkChunksTables_fnSpec_linked L tables ext₀ (M.externs.map Extern.sig) Γ₀ chunks
    hchk hu hcalls hndS.2.1 (fun nm hnm hm => hndS.2.2 nm hnm nm hm rfl)
    (fun g hg => hwf g ((hmemIff g).mp hg)) hsupp hext hext_uniq htables c hcMem f hfc

/-- **Closed Host Theorem (`linkChunksTables_fnSpec_host`):** links a closed (`M.externs = []`,
`ext₀ = []`) automated SCC chunk list directly into `sccTablesHost L tables [] chunks hchk`. -/
theorem autoSccChunksTables_link_host {T : Target} [PostPairOkTables T] (L : TargetLayout T)
    {lt : LegalTarget} (tables : List CallTable) {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} {M : Module}
    (hnoExt : M.externs = [])
    {chunks : List (ChunkTables T lt tables M.exits nX)}
    (hauto : autoSccChunksTables T lt tables [] nX hintsOf cfg M = .ok chunks)
    (hchk : checkLinkSccListTables L tables [] chunks = true)
    (hu : T.LabelsUnique (sccTablesHost L tables [] chunks hchk))
    (hwf : ∀ f ∈ M.fns, f.Wf)
    (htables : T.TablesOk (sccTablesHost L tables [] chunks hchk) tables)
    {f : Fn} (hf : f ∈ M.fns) :
    T.Defined (sccTablesHost L tables [] chunks hchk) f.name ∧
    T.FnSpec (sccTablesHost L tables [] chunks hchk) f.name
      (legalEnv lt (Env.onlyFn f (semChunksTables [] (fun _ _ _ _ _ _ _ => False) chunks))
        f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (sccBoundTables chunks f.name) nX := by
  obtain ⟨_, _, hcalls, _, hsupp, _, hmemIff⟩ := autoSccChunksTables_sound hauto
  rw [hnoExt, List.map_nil] at hcalls
  obtain ⟨c, hcMem, hfc⟩ := chunkTablesOps.mem_chunk_of_mem_allFns ((hmemIff f).mpr hf)
  exact linkChunksTables_fnSpec_host L tables chunks hchk hu hcalls
    (fun g hg => hwf g ((hmemIff g).mp hg)) hsupp htables c hcMem f hfc

/-- Zero-table closed host specialization automatically discharging BOTH `LabelsUnique` (via
`sccTablesNilLabelsUnique`) and `TablesOk` (via `Target.TablesOk_nil`). -/
theorem autoSccChunksTables_link_host_nil {T : Target} [PostPairOkTables T] (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) {lt : LegalTarget} {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} {M : Module}
    (hnoExt : M.externs = [])
    {chunks : List (ChunkTables T lt [] M.exits nX)}
    (hauto : autoSccChunksTables T lt [] [] nX hintsOf cfg M = .ok chunks)
    (hchk : checkLinkSccListTables L [] [] chunks = true)
    (hwf : ∀ f ∈ M.fns, f.Wf)
    {f : Fn} (hf : f ∈ M.fns) :
    T.Defined (sccTablesHost L [] [] chunks hchk) f.name ∧
    T.FnSpec (sccTablesHost L [] [] chunks hchk) f.name
      (legalEnv lt (Env.onlyFn f (semChunksTables [] (fun _ _ _ _ _ _ _ => False) chunks))
        f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (sccBoundTables chunks f.name) nX :=
  autoSccChunksTables_link_host L [] hnoExt hauto hchk
    (sccTablesNilLabelsUnique L hcl [] chunks hchk) hwf (Target.TablesOk_nil T _) hf

/-- Table-clean closed host specialization automatically discharging `LabelsUnique` via
`sccTablesLabelsUnique`. -/
theorem autoSccChunksTables_link_host_clean {T : Target} [PostPairOkTables T] (L : TargetLayout T)
    (hcl : Rega.LabelClean T.toIsa) (htcl : EmitTableClean T.toIsa) {lt : LegalTarget}
    (tables : List CallTable) {nX : Nat}
    {hintsOf : Fn → T.toIsa.Hints} {cfg : AutoBudgetCfg} {M : Module}
    (hnoExt : M.externs = [])
    {chunks : List (ChunkTables T lt tables M.exits nX)}
    (hauto : autoSccChunksTables T lt tables [] nX hintsOf cfg M = .ok chunks)
    (hchk : checkLinkSccListTables L tables [] chunks = true)
    (hwf : ∀ f ∈ M.fns, f.Wf)
    (htables : T.TablesOk (sccTablesHost L tables [] chunks hchk) tables)
    {f : Fn} (hf : f ∈ M.fns) :
    T.Defined (sccTablesHost L tables [] chunks hchk) f.name ∧
    T.FnSpec (sccTablesHost L tables [] chunks hchk) f.name
      (legalEnv lt (Env.onlyFn f (semChunksTables [] (fun _ _ _ _ _ _ _ => False) chunks))
        f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (sccBoundTables chunks f.name) nX :=
  autoSccChunksTables_link_host L tables hnoExt hauto hchk
    (sccTablesLabelsUnique L hcl htcl tables [] chunks hchk) hwf htables hf

/-! ## 5. Single-Pass Checked Host Bundle (`AutoLinkedSccTables`) -/

/-- Single-pass verified bundle produced by `autoLinkSccTables`: runs Tarjan `sccOrder`, tight
`BudgetFn` synthesis, `ChunkTables` compilation, and `checkLinkSccListTables` ONCE in a single
shared kernel pass, avoiding redundant re-reduction when projecting `host`, `bound`, `sem`, or
proving `linkChunksTables_fnSpec`. -/
structure AutoLinkedSccTables (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (tables : List CallTable) (ext₀ : List (SigEntry × Nat)) (nX : Nat)
    (hintsOf : Fn → T.toIsa.Hints) (cfg : AutoBudgetCfg) (M : Module) : Type 1 where
  chunks : List (ChunkTables T lt tables M.exits nX)
  auto_eq : autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M = .ok chunks
  linkCheck : checkLinkSccListTables L tables ext₀ chunks = true

/-- Run `autoSccChunksTables` and `checkLinkSccListTables` together in a single shared pass. -/
@[expose] def autoLinkSccTables (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (tables : List CallTable) (ext₀ : List (SigEntry × Nat)) (nX : Nat)
    (hintsOf : Fn → T.toIsa.Hints) (cfg : AutoBudgetCfg) (M : Module) :
    Except String (AutoLinkedSccTables T L lt tables ext₀ nX hintsOf cfg M) :=
  match hauto : autoSccChunksTables T lt tables ext₀ nX hintsOf cfg M with
  | .error e => .error e
  | .ok chunks =>
    if hchk : checkLinkSccListTables L tables ext₀ chunks = true then
      .ok { chunks, auto_eq := hauto, linkCheck := hchk }
    else
      .error "autoScc: checkLinkSccListTables failed"

/-- Extract `AutoLinkedSccTables` from a verified `(autoLinkSccTables ...).isOk = true` proof. -/
@[expose] def autoLinkSccTablesGet (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (tables : List CallTable) (ext₀ : List (SigEntry × Nat)) (nX : Nat)
    (hintsOf : Fn → T.toIsa.Hints) (cfg : AutoBudgetCfg) (M : Module)
    (hok : (autoLinkSccTables T L lt tables ext₀ nX hintsOf cfg M).isOk = true) :
    AutoLinkedSccTables T L lt tables ext₀ nX hintsOf cfg M :=
  exceptGetOk (autoLinkSccTables T L lt tables ext₀ nX hintsOf cfg M) hok

namespace AutoLinkedSccTables

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget} {tables : List CallTable}
  {ext₀ : List (SigEntry × Nat)} {nX : Nat} {hintsOf : Fn → T.toIsa.Hints}
  {cfg : AutoBudgetCfg} {M : Module}

@[expose] def host (A : AutoLinkedSccTables T L lt tables ext₀ nX hintsOf cfg M) : T.mach.Host :=
  sccTablesHost L tables ext₀ A.chunks A.linkCheck

@[expose] def bound (A : AutoLinkedSccTables T L lt tables ext₀ nX hintsOf cfg M) (nm : Sym) :
    Nat :=
  sccBoundTables A.chunks nm

@[expose] def sem (A : AutoLinkedSccTables T L lt tables ext₀ nX hintsOf cfg M)
    (Γ₀ : Env := fun _ _ _ _ _ _ _ => False) : Env :=
  semChunksTables (M.externs.map Extern.sig) Γ₀ A.chunks

theorem partition_tight (A : AutoLinkedSccTables T L lt tables ext₀ nX hintsOf cfg M) :
    A.chunks.map ChunkTables.fns = sccOrder M.fns ∧
    ∀ p ∈ A.chunks.zip (sccOrder M.fns), ChunkMatchesAutoScc hintsOf cfg p.1 p.2 :=
  autoSccChunksTables_partition_tight A.auto_eq

theorem fnSpec_linked [PostPairOkTables T]
    (A : AutoLinkedSccTables T L lt tables ext₀ nX hintsOf cfg M)
    (hu : T.LabelsUnique A.host) (Γ₀ : Env) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hext : ∀ p ∈ ext₀, T.FnSpec A.host p.1.1
      (legalEnv lt (Env.restrict Γ₀ (M.externs.map Extern.sig)) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : ∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2)
    (htables : T.TablesOk A.host tables) {f : Fn} (hf : f ∈ M.fns) :
    T.Defined A.host f.name ∧ T.FnSpec A.host f.name
      (legalEnv lt (Env.onlyFn f (A.sem Γ₀)) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (A.bound f.name) nX :=
  autoSccChunksTables_link_linked L tables A.auto_eq A.linkCheck hu Γ₀ hwf hext hext_uniq
    htables hf

theorem fnSpec_host_nil [PostPairOkTables T]
    (A : AutoLinkedSccTables T L lt [] [] nX hintsOf cfg M)
    (hcl : Rega.LabelClean T.toIsa) (hnoExt : M.externs = [])
    (hwf : ∀ f ∈ M.fns, f.Wf) {f : Fn} (hf : f ∈ M.fns) :
    T.Defined A.host f.name ∧ T.FnSpec A.host f.name
      (legalEnv lt (Env.onlyFn f (semChunksTables [] (fun _ _ _ _ _ _ _ => False) A.chunks))
        f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (A.bound f.name) nX :=
  autoSccChunksTables_link_host_nil L hcl hnoExt A.auto_eq A.linkCheck hwf hf

theorem fnSpec_host_clean [PostPairOkTables T]
    (A : AutoLinkedSccTables T L lt tables [] nX hintsOf cfg M)
    (hcl : Rega.LabelClean T.toIsa) (htcl : EmitTableClean T.toIsa) (hnoExt : M.externs = [])
    (hwf : ∀ f ∈ M.fns, f.Wf) (htables : T.TablesOk A.host tables) {f : Fn} (hf : f ∈ M.fns) :
    T.Defined A.host f.name ∧ T.FnSpec A.host f.name
      (legalEnv lt (Env.onlyFn f (semChunksTables [] (fun _ _ _ _ _ _ _ => False) A.chunks))
        f.name (lt.legalSig f.as) (lt.legalSig f.rs)) (A.bound f.name) nX :=
  autoSccChunksTables_link_host_clean L hcl htcl tables hnoExt A.auto_eq A.linkCheck hwf htables hf

end AutoLinkedSccTables

end LeanQbe.T
