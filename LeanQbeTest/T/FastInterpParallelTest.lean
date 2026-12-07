/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.FastInterp.Parallel.LratBigNum
import LeanQbeTest.T.FastInterp.Parallel.Kissat

/-!
# FastInterp Parallel Compilation Differential Test & Axiom Audit (`FastInterpParallelTest`)

Thin aggregator over the parallel-compiling `LeanQbeTest.T.FastInterp.Parallel.*` shards:
1. `Parallel.LratBigNum`: propositional pipeline equivalence, live `#guard` differential checks
   on `lratBytesModule` and `81`-fn `bignumFiMod`, plus `#print axioms` (`<= std3`) across all
   `ParallelCompile` exports.
2. `Parallel.Kissat`: live `#guard` differential equality + `sat3`/`php(3,2)` execution on
   `419`-fn `kissatFiMod` + `kissatFiPlan`.
-/
