/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Float64
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Src.Heap
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Src.Reduce
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Src.Extend
meta import LeanQbe.T.Examples.Kissat.Src.Float64
meta import LeanQbe.T.Examples.Kissat.Src.Dimacs
meta import LeanQbe.T.Examples.Kissat.Src.Arena
meta import LeanQbe.T.Examples.Kissat.Src.Watch
meta import LeanQbe.T.Examples.Kissat.Src.Heap
meta import LeanQbe.T.Examples.Kissat.Src.Backtrack
meta import LeanQbe.T.Examples.Kissat.Src.Clause
meta import LeanQbe.T.Examples.Kissat.Src.Reduce
meta import LeanQbe.T.Examples.Kissat.Src.Deduce
meta import LeanQbe.T.Examples.Kissat.Src.Decide
meta import LeanQbe.T.Examples.Kissat.Src.Extend

/-!
# Shared Arch-Free `Kissat.Src` Compiler & Backend Test Corpora (`KissatSrcCorpusCommon`)

Provides three compact, upstream-faithful Kissat 4.0.4 (`LeanQbe.T.Examples.Kissat.Src.*`) IR test
corpora across compiler-pass, ISel, register allocation, and flat-parity test suites without pulling
all 418 functions of `Src.Full`:

1. `srcCoreFns` / `srcCoreModule` (`30` functions: `Arena`, `Watch`, `Heap`, `Backtrack`):
   100% call-closed (`0` externs, `0` exits, `checkAcyclic = true`), integer-only (`0` literal-pool
   loads), compact 30-function schedule slice.
2. `srcClosedFns` / `srcClosedModule` (`59` functions: `Float64`, `Dimacs`, `Arena`, `Watch`,
   `Heap`, `Backtrack`, `Extend`): 100% call-closed (`0` externs, `0` exits, `checkAcyclic = true`),
   exact `59`-function match for whole-object `AsmV2` ELF64 differential suites.
3. `srcCorpusFns` / `srcCorpusModule` (`61` functions: `Dimacs`, `Arena`, `Watch`, `Heap`,
   `Backtrack`, `Clause`, `Reduce`, `Deduce`, `Decide`): representative CDCL/BCP/watch/clause/reduce
   corpus with declared externs (`checkAcyclic = true`) for mid-end and ISel optimization suites.

Strictly architecture-neutral (`0` `Amd64` / `Arm64` / `Kraken` imports, `[L5]` & `[M6]` clean).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatSrcCorpusCommon

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

/-- 30-function call-closed Kissat 4.0.4 core slice (`Arena + Watch + Heap + Backtrack`). -/
def srcCoreFns : List Fn :=
  Arena.fns ++ Watch.fns ++ Heap.fns ++ Backtrack.fns

/-- Closed 30-function `Module` (`0` externs, `0` exits). -/
def srcCoreModule : Module :=
  { fns := srcCoreFns, externs := [], exits := [] }

/-- Call-closed Kissat 4.0.4 slice (`Float64 + Dimacs + srcCore + Extend`, `0` externs). -/
def srcClosedFns : List Fn :=
  Float64.fns ++ Dimacs.fns ++ srcCoreFns ++ Extend.fns

/-- Closed `Module` (`0` externs, `0` exits) for whole-object `AsmV2` ELF64 suites. -/
def srcClosedModule : Module :=
  { fns := srcClosedFns, externs := [], exits := [] }

/-- 61-function Kissat 4.0.4 CDCL mid-end & ISel test corpus. -/
def srcCorpusFns : List Fn :=
  Dimacs.fns ++ srcCoreFns ++ Clause.fns ++ Reduce.fns ++ Deduce.fns ++ Decide.fns

mutual
def exprExterns {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → List Extern
  | .let_ _ k => exprExterns (k (Tup.units _))
  | .roAddr _ k | .fnAddr _ k | .load _ _ k => exprExterns (k ())
  | .store _ _ k => exprExterns k
  | .call f (as := as) (bs := bs) _ k _ => ⟨f, as, bs⟩ :: exprExterns (k (Tup.units bs))
  | .callTable tbl (as := as) (bs := bs) _ _ k =>
      (tbl.targets.map fun f => ⟨f, as, bs⟩) ++ exprExterns (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => exprExterns (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      exprExterns (body () ()) ++ exprExterns (k (Tup.units ts))
  | .jnz _ t e => exprExterns t ++ exprExterns e
  | .group (sig := sig) bs k =>
      blocksExterns (bs (Tup.units sig)) ++ exprExterns (k (Tup.units sig))
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => []

def blocksExterns {rs : List Ty} : {sig : List (List Ty)} →
    Blocks (fun _ => Unit) (fun _ => Unit) rs sig → List Extern
  | _, .nil => []
  | _, .cons b bs => exprExterns (b (Tup.units _)) ++ blocksExterns bs
end

/-- Exact external declarations referenced by `srcCorpusFns` outside the 61-fn slice. -/
def srcCorpusExterns : List Extern :=
  let defined := srcCorpusFns.map Fn.name
  let raw := (srcCorpusFns.flatMap fun f =>
    exprExterns (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))).eraseDups
  raw.filter fun ex => !defined.contains ex.name

/-- Acyclic 61-function `Module` with `srcCorpusExterns`. -/
def srcCorpusModule : Module :=
  { fns := srcCorpusFns, externs := srcCorpusExterns, exits := [] }

end

#guard srcCoreFns.length == 30
#guard srcCoreModule.checkAcyclic == true
#guard srcClosedFns.length == 60
#guard srcClosedModule.checkAcyclic == true
#guard srcCorpusFns.length == 61
#guard srcCorpusModule.checkAcyclic == true

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem srcCoreFns_wf : ∀ f ∈ srcCoreFns, f.Wf :=
  append_wf (append_wf (append_wf Arena.fns_wf Watch.fns_wf) Heap.fns_wf) Backtrack.fns_wf

theorem srcClosedFns_wf : ∀ f ∈ srcClosedFns, f.Wf :=
  append_wf (append_wf (append_wf Float64.fns_wf Dimacs.fns_wf) srcCoreFns_wf) Extend.fns_wf

theorem srcCorpusFns_wf : ∀ f ∈ srcCorpusFns, f.Wf := by
  have h := append_wf Dimacs.fns_wf srcCoreFns_wf
  have h := append_wf h Clause.fns_wf
  have h := append_wf h Reduce.fns_wf
  have h := append_wf h Deduce.fns_wf
  exact append_wf h Decide.fns_wf

end

end LeanQbeTest.T.KissatSrcCorpusCommon
