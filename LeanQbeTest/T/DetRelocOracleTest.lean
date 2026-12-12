/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.DetRelocOracle
meta import LeanQbeTest.T.SegCertCrossOracle
meta import LeanQbe.T.Det.RelocCheck
meta import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
meta import LeanQbe.T.Examples.Kissat.Src.Dimacs
meta import LeanQbe.T.Examples.Kissat.Src.Bump
meta import LeanQbe.T.Examples.Kissat.Src.PropSearch
meta import LeanQbe.T.Examples.Kissat.Src.Congruence
meta import LeanQbe.T.Examples.Kissat.Src.Sweep

/-!
# Automated `DetRelocOracle` & `SegCertCrossOracle` Unit Tests (`DetRelocOracleTest`)

Exercises:
1. Kleene + loop-widening + greedy-minimization `inferBlockHints` on synthetic pointer loops,
   scalar-counter widening, and nullable `optPtrOff` joins (plus kernel `t_kernel_rfl` check).
2. Live `inferBlockHints` + `Fn.relocCheck` verification on complex real Kissat V2 functions
   (`kissat_skip_ws_comments`, `kissat_sort_bump_queue`, `kissat_search_propagate`,
   `kissat_congruence_forward_subsume`, `kissat_congruence`, `kissat_sweep_substitute_literal`).
3. Symbol-keyed `renderDetShardLean` / `renderKissatDetAllLean` hygiene (`<= 100` cols, `0` raw
   `fns[i]` array lookups, `M4`-clean `public section`).
4. `packCrossOracleShards` `_decCross` varint encoding, sharding, and `<= 100`-col formatting.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.DetRelocOracleTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.DetReloc

/-! ## 1. Synthetic Pointer-Loop & `optPtrOff` Kernel + Oracle Verification -/

/-- Simple loop advancing a `kDataPtr` (`p + 4`) while incrementing counter `i` (`0 .. n`):
requires `[kDataPtr, kScal]` at loop header `0` via scalar-counter widening. -/
private def fnPtrCounterLoop : Fn :=
  ⟨"ptr_counter_loop", [i64, i64], [i64], fun _ _ (p0, n, ()) =>
    .group (sig := [[i64, i64]])
      (fun (loop, ()) =>
        .cons (ts := [i64, i64]) (fun (p, i, ()) =>
          .let_ ⟨.cmp .uge i64 .bool rfl, (.var i, .var n, ())⟩ fun (done, ()) =>
          .jnz (.var done)
            (.ret (.var i, ()))
            (.load i32 (.var p) fun _ =>
              .let_ ⟨.add i64, (.var p, .imm 4#64, ())⟩ fun (p1, ()) =>
              .let_ ⟨.add i64, (.var i, .imm 1#64, ())⟩ fun (i1, ()) =>
              .jump loop (.var p1, .var i1, ())))
        .nil)
      (fun (loop, ()) => .jump loop (.var p0, .imm 0#64, ()))⟩

private def sigPtrCounterLoop : RelocSig :=
  mkSig [kDataPtr, kScal] [kScal]

private theorem fnPtrCounterLoop_unhinted_false :
    fnPtrCounterLoop.relocCheck kissatRelocCfg (fun _ => none) .empty sigPtrCounterLoop = false :=
  by t_kernel_rfl

private theorem fnPtrCounterLoop_hinted_true :
    fnPtrCounterLoop.relocCheck kissatRelocCfg (fun _ => none)
      (Trie.empty.insert 0 [kDataPtr, kScal]) sigPtrCounterLoop = true :=
  by t_kernel_rfl

/-- Join block merging a bounded `.ptr 2 (.bnd 0 0)` arm and `0` (`NULL`) into `.optPtr 2 true`. -/
private def fnNullOrPtrJoin : Fn :=
  ⟨"null_or_ptr_join", [i64, .bool], [i64], fun _ _ (p0, flag, ()) =>
    .group (sig := [[i64]])
      (fun _ =>
        .cons (ts := [i64]) (fun (q, ()) =>
          .let_ ⟨.cmp .eq i64 .bool rfl, (.var q, .imm 0#64, ())⟩ fun (isNull, ()) =>
          .jnz (.var isNull)
            (.ret (.imm 0#64, ()))
            (.load i64 (.var q) fun v => .ret (.var v, ())))
        .nil)
      (fun (join, ()) =>
        .jnz (.var flag)
          (.jump join (.var p0, ()))
          (.jump join (.imm 0#64, ())))⟩

private def sigNullOrPtrJoin : RelocSig :=
  mkSig [.ptr 2 (.bnd 0 0), kScal] [kScal]

private theorem fnNullOrPtrJoin_hinted_true :
    fnNullOrPtrJoin.relocCheck kissatRelocCfg (fun _ => none)
      (Trie.empty.insert 0 [.optPtr 2 true]) sigNullOrPtrJoin = true :=
  by t_kernel_rfl

/-! ## 2. Live `DetRelocOracle` & `SegCertCrossOracle` Execution Guard -/

meta section

open LeanQbeTest.T.DetRelocOracle
open LeanQbeTest.T.SegCertOracle

private def assertTrue (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw (IO.userError s!"DetRelocOracleTest failed: {label}")

private def checkRealKissatFn (fns : List Fn) (nm : Sym) : IO Unit := do
  let some fn := fns.find? (·.name == nm)
    | throw (IO.userError s!"missing Kissat fn '{nm}'")
  let some sig := kissatPhaseTbl.lookup nm
    | throw (IO.userError s!"missing kissatPhaseTbl sig for '{nm}'")
  let h := inferBlockHints kissatRelocCfg kissatPhaseTbl.lookup sig fn
  assertTrue s!"relocCheck {nm}" (fn.relocCheck kissatRelocCfg kissatPhaseTbl.lookup h sig)

#eval show IO Unit from do
  -- 1. Synthetic hint inference matches exact minimal hints
  let hLoop := inferBlockHints kissatRelocCfg (fun _ => none) sigPtrCounterLoop fnPtrCounterLoop
  assertTrue "ptr_counter_loop hints"
    (fnPtrCounterLoop.relocCheck kissatRelocCfg (fun _ => none) hLoop sigPtrCounterLoop &&
      sortedTrieEntries hLoop == [(0, [kDataPtr, kScal])])

  let hJoin := inferBlockHints kissatRelocCfg (fun _ => none) sigNullOrPtrJoin fnNullOrPtrJoin
  assertTrue "null_or_ptr_join hints"
    (fnNullOrPtrJoin.relocCheck kissatRelocCfg (fun _ => none) hJoin sigNullOrPtrJoin)

  -- 2. Tough real Kissat V2 multi-loop / multi-region functions
  checkRealKissatFn LeanQbe.T.Examples.Kissat.Src.Dimacs.fns "kissat_skip_ws_comments"
  checkRealKissatFn LeanQbe.T.Examples.Kissat.Src.Bump.fns "kissat_sort_bump_queue"
  checkRealKissatFn LeanQbe.T.Examples.Kissat.Src.PropSearch.fns "kissat_search_propagate"
  checkRealKissatFn LeanQbe.T.Examples.Kissat.Src.Congruence.fns "kissat_congruence"
  checkRealKissatFn LeanQbe.T.Examples.Kissat.Src.Congruence.fns
    "kissat_congruence_forward_subsume"
  checkRealKissatFn LeanQbe.T.Examples.Kissat.Src.Sweep.fns "kissat_sweep_substitute_literal"

  -- 3. Symbol-keyed DetReloc shard & All.lean rendering (`0` raw `fns[i]` indices, <= 100 cols)
  let dimFns := LeanQbe.T.Examples.Kissat.Src.Dimacs.fns
  let hm ← match inferModuleBlockHints kissatRelocCfg kissatPhaseTbl dimFns with
    | .ok x => pure x
    | .error e => throw (IO.userError e)
  let items : List DetShardItem := [
    { segName := "Dimacs", fnsExpr := "Dimacs.fns", fns := dimFns },
    { segName := "Internal", fnsExpr := "internalPhaseFns", fns := [],
      isFiltered := true, filterDefName? := some "internalPhaseFns" }
  ]
  let shardSrc := renderDetShardLean 2 items hm kissatDefaultEntrySpecs
  assertTrue "shard <= 100 cols" ((shardSrc.splitOn "\n").all (·.length ≤ 100))
  assertTrue "shard symbol-keyed find?" (shardSrc.contains "Internal.fns.find?")
  assertTrue "shard 0 raw fns[i]" (!shardSrc.contains ".fns[")

  let allSegs := [
    ("Dimacs", dimFns),
    ("Sweep", LeanQbe.T.Examples.Kissat.Src.Sweep.fns)
  ]
  let allSrc := renderKissatDetAllLean allSegs (buildKissatDetShards allSegs)
    kissatDefaultEntrySpecs
  assertTrue "All.lean <= 100 cols" ((allSrc.splitOn "\n").all (·.length ≤ 100))
  assertTrue "All.lean find_getD_mem" (allSrc.contains "find_getD_mem (by decide)")
  assertTrue "All.lean 0 raw fns[i]" (!allSrc.contains ".fns[")

  -- 4. CrossOracle `_decCross` varint encoding & shard packing (`<= 100` cols)
  let bigNums := (List.range 300).map fun i => i * 1000000007 + 6
  let (files, resolved) := packCrossOracleShards [
    ("x64", "toy_fn_a", bigNums),
    ("arm", "toy_fn_a", bigNums.take 50)
  ]
  assertTrue "CrossOracle 1 shard" (files.length == 1 && resolved.length == 2)
  for (_, src) in files do
    assertTrue "CrossOracle <= 100 cols" ((src.splitOn "\n").all (·.length ≤ 100))
    assertTrue "CrossOracle _decCross helper"
      (src.contains "def _decCross (s : String) : List Nat :=")
    assertTrue "CrossOracle x64 _decCross"
      (src.contains "def cd_x64_toy_fn_a : List Nat := _decCross")
    assertTrue "CrossOracle arm _decCross"
      (src.contains "def cd_arm_toy_fn_a : List Nat := _decCross")
    assertTrue "CrossOracle no legacy chunks"
      (!src.contains "cd_x64_toy_fn_a_c2" && !src.contains "cd_arm_toy_fn_a_c0")

end


#assert_std3 fnPtrCounterLoop_unhinted_false
#assert_std3 fnPtrCounterLoop_hinted_true
#assert_std3 fnNullOrPtrJoin_hinted_true

end LeanQbeTest.T.DetRelocOracleTest
