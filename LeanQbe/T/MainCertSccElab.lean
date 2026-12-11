/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.RegaFlatLemmas
public meta import Lean
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.MainFlat
public meta import LeanQbe.T.Scc

/-!
# Flat-Path Budget-SCC Kernel Bridge & Meta Lowerer (`MainCertSccElab`)

Elab-only first-order `TFlatFn` mirror, soundness bridge, and parallel meta lowerer extracted out
of `MainCertScc.lean` so `MainCertScc` and all downstream `LinkedCertScc` consumers carry zero
dependency (public, private, or meta) on `MainCertFlat`, `MainFlat`, or `OptFlat*`:

* `FlatBudgetFn`, `FlatBudgetFn.toBudgetFn`.
* `compileModuleBudgetRecAuxFlat`, `compileModuleBudgetRecAuxSupp_of_flat_eq`.
* `evalLowerFlatSccItems`: pure-executable parallel `MainFlat` lowerer invoked by
  `compile_linked_budget_scc! ... (flat := true)`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open LeanQbe.T.LinkRec

/-- First-order `TFlatFn` bundle mirroring `BudgetFn` without PHOAS closures. -/
structure FlatBudgetFn where
  toFlat : TFlatFn
  maxFrame : Nat
  minEntry : Nat := maxFrame

/-- Denotes a `FlatBudgetFn` back to a PHOAS `BudgetFn` (`toFlat.toFn`). -/
@[expose] def FlatBudgetFn.toBudgetFn (b : FlatBudgetFn) : BudgetFn :=
  ⟨b.toFlat.toFn, b.maxFrame, b.minEntry⟩

/-- First-order mirror of `compileModuleBudgetRecAuxSupp` executing `MainFlat` passes. -/
@[expose] def compileModuleBudgetRecAuxFlat (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) :
    List FlatBudgetFn → List I.Hints → Except String (List I.Directive)
  | [], [] => .ok []
  | bf :: bfs, h :: hs =>
    let f := bf.toFlat
    if !f.wfCheck then .error s!"{f.name}: wfCheck failed"
    else
      let ef := earlyOptFlat f
      if ef.supportsSource lt then
        let mf := midStageFlat lt ef
        let ext := TFlat.ext mf.body
        let fakeBfn : BudgetFn :=
          { toFn := ⟨f.name, [], [], fun _ _ _ => .hlt⟩
            maxFrame := bf.maxFrame
            minEntry := bf.minEntry }
        match Rega.lowerFlatFn I h ext mf,
              checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX h ext fakeBfn with
        | .ok c, true =>
          match compileModuleBudgetRecAuxFlat I lt raBytes recSigs extCallees exits nX bfs hs with
          | .ok cs => .ok (I.postPair c ++ cs) | .error e => .error e
        | .error e, _ => .error s!"{f.name}: {e}"
        | _, false => .error s!"{f.name}: budget check failed"
      else .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleBudgetRec: fn/hints length mismatch"

section FlatBridge
attribute [local irreducible] earlyOptFlat midStageFlat

private theorem compileModuleBudgetRecAuxSupp_of_flat (I : Isa) (lt : LegalTarget)
    (raBytes : Nat) (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) :
    ∀ (fbfs : List FlatBudgetFn) (hs : List I.Hints) (code : List I.Directive),
      compileModuleBudgetRecAuxFlat I lt raBytes recSigs extCallees exits nX fbfs hs =
        .ok code →
      compileModuleBudgetRecAuxSupp I lt raBytes recSigs extCallees exits nX
        (fbfs.map FlatBudgetFn.toBudgetFn) hs = .ok code
  | [], [], _, h => h
  | [], _ :: _, _, h | _ :: _, [], _, h => by
      dsimp only [compileModuleBudgetRecAuxFlat] at h; cases h
  | bf :: fbfs, h :: hs, code, hok => by
      dsimp only [compileModuleBudgetRecAuxFlat] at hok
      cases hwf : bf.toFlat.wfCheck
      · simp only [hwf, Bool.not_false, ↓reduceIte] at hok; cases hok
      · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have heowf := earlyOptFlat_wfCheck bf.toFlat hwf
        have heoto := earlyOptFlat_toFn bf.toFlat hwf
        have hsupp_eq : (bf.toFlat.toFn.earlyOpt).body.supportsSource lt =
            (earlyOptFlat bf.toFlat).supportsSource lt := by
          rw [← heoto]; exact TFlatFn.supportsSource_eq lt (earlyOptFlat bf.toFlat) heowf
        cases hsup : (earlyOptFlat bf.toFlat).supportsSource lt
        · simp only [hsup, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
        · simp only [hsup, ↓reduceIte] at hok
          have hmwf := midStageFlat_wfCheck lt (earlyOptFlat bf.toFlat) heowf
          have hmto := midStageFlat_toFn lt (earlyOptFlat bf.toFlat) heowf
          let ef := earlyOptFlat bf.toFlat
          let mf := midStageFlat lt ef
          have hext : TFlat.ext mf.body = Fn.ext (Fn.midFromEarly lt bf.toFlat.toFn.earlyOpt) := by
            rw [TFlat.ext_eq_fn_ext mf hmwf, hmto, heoto]
          have hlow : Rega.lowerFlatFn I h (TFlat.ext mf.body) mf =
              Rega.lowerFn I h (Fn.ext (Fn.midFromEarly lt bf.toFlat.toFn.earlyOpt))
                (Fn.midFromEarly lt bf.toFlat.toFn.earlyOpt) := by
            rw [hext]
            have h1 := Rega.lowerFlatFn_eq_lowerFn I h
              (Fn.ext (Fn.midFromEarly lt bf.toFlat.toFn.earlyOpt)) mf hmwf
            rwa [hmto, heoto] at h1
          have hchk : checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX h
                (TFlat.ext mf.body) ⟨⟨bf.toFlat.name, [], [], fun _ _ _ => .hlt⟩,
                  bf.maxFrame, bf.minEntry⟩ =
              checkAndBoundBudgetRecExt I raBytes recSigs extCallees exits nX h
                (Fn.ext (Fn.midFromEarly lt bf.toFlat.toFn.earlyOpt))
                { toFn := bf.toFlat.toFn, maxFrame := bf.maxFrame, minEntry := bf.minEntry } := by
            rw [← hext]; rfl
          dsimp only [List.map, compileModuleBudgetRecAuxSupp]
          simp only [FlatBudgetFn.toBudgetFn, hsupp_eq, hsup, ↓reduceIte]
          rw [← hlow, ← hchk]
          split at hok
          · rename_i c _ hlowOk hcbOk
            split at hok
            · rename_i cs hrest
              rw [hlowOk, hcbOk]
              dsimp only
              have ih := compileModuleBudgetRecAuxSupp_of_flat I lt raBytes recSigs extCallees
                exits nX fbfs hs cs hrest
              rw [ih]; exact hok
            · simp at hok
          · cases hok
          · cases hok

theorem compileModuleBudgetRecAuxSupp_of_flat_eq {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {bfs : List BudgetFn} {fbfs : List FlatBudgetFn} {hs : List I.Hints}
    {code : List I.Directive}
    (hbfs : bfs = fbfs.map FlatBudgetFn.toBudgetFn)
    (hok : compileModuleBudgetRecAuxFlat I lt raBytes recSigs extCallees exits nX fbfs hs =
      .ok code) :
    compileModuleBudgetRecAuxSupp I lt raBytes recSigs extCallees exits nX bfs hs = .ok code := by
  subst hbfs
  exact compileModuleBudgetRecAuxSupp_of_flat I lt raBytes recSigs extCallees exits nX
    fbfs hs code hok

end FlatBridge

meta section

mutual
private def tflatCalleesAux {rs : List Ty} : TFlat rs → List SigEntry → List SigEntry
  | .let_ _ k, cs | .roAddr _ k, cs | .load _ _ k, cs | .store _ _ k, cs => tflatCalleesAux k cs
  | .call f (as := as) bs _ k _, cs =>
      tflatCalleesAux k (addCalleeEntry (f, as, bs) cs)
  | .callTable tbl (as := as) bs _ _ k, cs =>
      tflatCalleesAux k (tbl.targets.foldl (fun acc f => addCalleeEntry (f, as, bs) acc) cs)
  | .stackalloc _ _ _ body k, cs => tflatCalleesAux k (tflatCalleesAux body cs)
  | .jnz _ t e, cs => tflatCalleesAux e (tflatCalleesAux t cs)
  | .jump _ _, cs | .ret _, cs | .exit _ _, cs | .hlt, cs => cs
  | .group bodies k, cs => tblocksCalleesAux bodies (tflatCalleesAux k cs)

private def tblocksCalleesAux {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List SigEntry → List SigEntry
  | _, .nil, cs => cs
  | _, .cons b bs, cs => tblocksCalleesAux bs (tflatCalleesAux b cs)
end

mutual
private def tflatExitsOk (exits : List Sym) {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k =>
      tflatExitsOk exits k
  | .stackalloc _ _ _ body k => tflatExitsOk exits body && tflatExitsOk exits k
  | .jnz _ t e => tflatExitsOk exits t && tflatExitsOk exits e
  | .jump _ _ | .ret _ | .hlt => true
  | .exit f _ => exits.any (· == f)
  | .group bodies k => tblocksExitsOk exits bodies && tflatExitsOk exits k

private def tblocksExitsOk (exits : List Sym) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => tflatExitsOk exits b && tblocksExitsOk exits bs
end

private def evalOneFnStage1Flat (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (f : TFlatFn) : Except String (Sym × I.Hints × TFlatFn × Rega.Ext) :=
  if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
  else
    let ef := earlyOptFlat f
    if !ef.supportsSource lt then .error s!"{f.name}: unsupported source op for target"
    else
      let mf := midStageFlat lt ef
      .ok (f.name, hintsOf mf.toFn, mf, TFlat.ext mf.body)

private def spawnLowerFlatItems {α β : Type _} (I : Isa) (lt : LegalTarget)
    (hintsOf : Fn → I.Hints) (xs : List α) (getFn : α → TFlatFn)
    (mkOut : Sym → I.Hints → List I.Directive → TFlatFn → Rega.Ext → α → β) :
    Except String (List β) :=
  let tasks := xs.map fun x => Task.spawn fun () =>
    match evalOneFnStage1Flat I lt hintsOf (getFn x) with
    | .error e => .error e
    | .ok (nm, h, mf, ext) =>
      match Rega.lowerFlatFn I h ext mf with
      | .ok c => .ok (mkOut nm h (I.postPair c) mf ext x)
      | .error e => .error s!"{nm}: {e}"
  let rec collect : List (Task (Except String β)) → Except String (List β)
    | [] => .ok []
    | t :: ts => do let v ← t.get; .ok (v :: (← collect ts))
  collect tasks

/-- Pure-executable parallel `MainFlat` lowerer for `compile_linked_budget_scc! ... (flat := true)`.
Returns raw item tuples matching `SccItem` fields with zero dependency on `MainCertScc`. -/
def evalLowerFlatSccItems (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (exits : List Sym) (items : List (TFlatFn × Nat × Nat)) :
    Except String (List (Sym × SigEntry × SigEntry × I.Hints × List I.Directive ×
      Rega.Ext × List SigEntry × Bool × Nat × Nat)) :=
  spawnLowerFlatItems I lt hintsOf items (·.1) fun nm h c mf ext it =>
    let (tf, maxFrame, minEntry) := it
    let cals := (tflatCalleesAux tf.body []).reverse
    (nm, (tf.name, tf.as, tf.rs), (mf.name, mf.as, mf.rs), h, c, ext, cals,
      tflatExitsOk exits tf.body, (maxFrame, minEntry))

end

/-! ## Table-Aware Flat-Path Budget-SCC Bridge & Meta Lowerer (`IC-4a`) -/

@[expose] def compileModuleBudgetRecTablesAuxFlat (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable) :
    List FlatBudgetFn → List I.Hints → Except String (List I.Directive)
  | [], [] => .ok []
  | bf :: bfs, h :: hs =>
    let f := bf.toFlat
    if !f.wfCheck then .error s!"{f.name}: wfCheck failed"
    else
      let ef := earlyOptFlat f
      if ef.supportsSourceTables lt then
        let mf := midStageFlatTables lt ef
        let ext := TFlat.ext mf.body; let ftbls := TFlat.tables mf.body
        let fakeBfn : BudgetFn :=
          { toFn := ⟨f.name, [], [], fun _ _ _ => .hlt⟩,
            maxFrame := bf.maxFrame, minEntry := bf.minEntry }
        if checkTablesIn ftbls tables then
          match Rega.lowerFlatFnTables I h ext mf ftbls,
                checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX h ext
                  ftbls fakeBfn with
          | .ok c, true =>
            match compileModuleBudgetRecTablesAuxFlat I lt raBytes recSigs extCallees exits nX
                tables bfs hs with
            | .ok cs => .ok (I.postPair c ++ cs) | .error e => .error e
          | .error e, _ => .error s!"{f.name}: {e}"
          | _, false => .error s!"{f.name}: budget check failed"
        else .error s!"{f.name}: undeclared call table"
      else .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleBudgetRecTables: fn/hints length mismatch"

section FlatTablesBridge
attribute [local irreducible] earlyOptFlat midStageFlatTables

private theorem compileModuleBudgetRecTablesAuxSupp_of_flat (I : Isa) (lt : LegalTarget)
    (raBytes : Nat) (recSigs : List SigEntry) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable) :
    ∀ (fbfs : List FlatBudgetFn) (hs : List I.Hints) (code : List I.Directive),
      compileModuleBudgetRecTablesAuxFlat I lt raBytes recSigs extCallees exits nX tables
        fbfs hs = .ok code →
      compileModuleBudgetRecTablesAuxSupp I lt raBytes recSigs extCallees exits nX tables
        (fbfs.map FlatBudgetFn.toBudgetFn) hs = .ok code
  | [], [], _, h => h
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    dsimp only [compileModuleBudgetRecTablesAuxFlat] at h; cases h
  | bf :: fbfs, h :: hs, code, hok => by
    dsimp only [compileModuleBudgetRecTablesAuxFlat] at hok
    cases hwf : bf.toFlat.wfCheck
    · simp only [hwf, Bool.not_false, ↓reduceIte] at hok; cases hok
    · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have heowf := earlyOptFlat_wfCheck bf.toFlat hwf
      have heoto := earlyOptFlat_toFn bf.toFlat hwf
      have hsupp_eq : (bf.toFlat.toFn.earlyOpt).body.supportsSourceTables lt =
          (earlyOptFlat bf.toFlat).supportsSourceTables lt := by
        rw [← heoto]; exact TFlatFn.supportsSourceTables_eq lt (earlyOptFlat bf.toFlat) heowf
      cases hsup : (earlyOptFlat bf.toFlat).supportsSourceTables lt
      · simp only [hsup, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
      · simp only [hsup, ↓reduceIte] at hok
        let ef := earlyOptFlat bf.toFlat
        let mf := midStageFlatTables lt ef
        have hmwf := midStageFlatTables_wfCheck lt ef heowf
        have hmto := midStageFlatTables_toFn lt ef heowf
        let pmf := bf.toFlat.toFn.midTables lt
        have hmf_eq : mf.toFn = pmf := by dsimp only [pmf, Fn.midTables]; rw [hmto, heoto]
        have hext : TFlat.ext mf.body = pmf.ext := by rw [TFlat.ext_eq_fn_ext mf hmwf, hmf_eq]
        have htbls : TFlat.tables mf.body = pmf.tables := by
          rw [TFlat.tables_eq_fn_tables mf hmwf, hmf_eq]
        have hlow : Rega.lowerFlatFnTables I h (TFlat.ext mf.body) mf (TFlat.tables mf.body) =
            Rega.lowerFn I h pmf.ext pmf pmf.tables := by
          rw [hext, htbls]
          have h1 := Rega.lowerFlatFnTables_eq_lowerFn I h pmf.ext mf pmf.tables hmwf
          rwa [hmf_eq] at h1
        have hchk : checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX h
              (TFlat.ext mf.body) (TFlat.tables mf.body)
              ⟨⟨bf.toFlat.name, [], [], fun _ _ _ => .hlt⟩, bf.maxFrame, bf.minEntry⟩ =
            checkAndBoundBudgetRecExtTables I raBytes recSigs extCallees exits nX h
              pmf.ext pmf.tables
              { toFn := bf.toFlat.toFn, maxFrame := bf.maxFrame, minEntry := bf.minEntry } := by
          rw [← hext, ← htbls]; rfl
        dsimp only [List.map]; unfold FlatBudgetFn.toBudgetFn compileModuleBudgetRecTablesAuxSupp
        dsimp only; simp only [hsupp_eq, hsup, ↓reduceIte]
        dsimp only [pmf] at hlow hchk htbls
        rw [← hlow, ← hchk, ← htbls]
        dsimp only [mf, ef] at hok ⊢
        cases htin : checkTablesIn
            (TFlat.tables (midStageFlatTables lt (earlyOptFlat bf.toFlat)).body) tables
        · simp only [htin, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
        · simp only [htin, ↓reduceIte] at hok ⊢
          split at hok
          · rename_i c _ hlowOk hcbOk
            split at hok
            · rename_i cs hrest
              rw [hlowOk, hcbOk]; dsimp only
              have ih := compileModuleBudgetRecTablesAuxSupp_of_flat I lt raBytes recSigs
                extCallees exits nX tables fbfs hs cs hrest
              unfold FlatBudgetFn.toBudgetFn at ih
              rw [ih]; exact hok
            · simp at hok
          · cases hok
          · cases hok

theorem compileModuleBudgetRecTablesAuxSupp_of_flat_eq {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {recSigs : List SigEntry} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {tables : List CallTable} {bfs : List BudgetFn} {fbfs : List FlatBudgetFn} {hs : List I.Hints}
    {code : List I.Directive}
    (hbfs : bfs = fbfs.map FlatBudgetFn.toBudgetFn)
    (hok : compileModuleBudgetRecTablesAuxFlat I lt raBytes recSigs extCallees exits nX tables
      fbfs hs = .ok code) :
    compileModuleBudgetRecTablesAuxSupp I lt raBytes recSigs extCallees exits nX tables
      bfs hs = .ok code := by
  subst hbfs
  exact compileModuleBudgetRecTablesAuxSupp_of_flat I lt raBytes recSigs extCallees exits nX
    tables fbfs hs code hok

end FlatTablesBridge

meta section

private def evalOneFnStage1FlatTables (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (f : TFlatFn) : Except String (Sym × I.Hints × TFlatFn × Rega.Ext × List CallTable) :=
  if !f.wfCheck then .error s!"{f.name}: flat wfCheck failed"
  else
    let ef := earlyOptFlat f
    if !ef.supportsSourceTables lt then .error s!"{f.name}: unsupported source op for target"
    else
      let mf := midStageFlatTables lt ef
      .ok (f.name, hintsOf mf.toFn, mf, TFlat.ext mf.body, TFlat.tables mf.body)

def evalLowerFlatSccItemsTables (I : Isa) (lt : LegalTarget) (hintsOf : Fn → I.Hints)
    (exits : List Sym) (items : List (TFlatFn × Nat × Nat)) :
    Except String (List (Sym × SigEntry × SigEntry × I.Hints × List I.Directive ×
      Rega.Ext × List CallTable × List SigEntry × Bool × Nat × Nat)) :=
  let tasks := items.map fun it => Task.spawn fun () =>
    let (tf, maxFrame, minEntry) := it
    match evalOneFnStage1FlatTables I lt hintsOf tf with
    | .error e => .error e
    | .ok (nm, h, mf, ext, ftbls) =>
      match Rega.lowerFlatFnTables I h ext mf ftbls with
      | .ok c =>
        let cals := (tflatCalleesAux tf.body []).reverse
        .ok (nm, (tf.name, tf.as, tf.rs), (mf.name, mf.as, mf.rs), h, I.postPair c, ext, ftbls,
          cals, tflatExitsOk exits tf.body, (maxFrame, minEntry))
      | .error e => .error s!"{nm}: {e}"
  let rec collect : List (Task (Except String _)) → Except String (List _)
    | [] => .ok [] | t :: ts => do let v ← t.get; .ok (v :: (← collect ts))
  collect tasks

end

end LeanQbe.T
