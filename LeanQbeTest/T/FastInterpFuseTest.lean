/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.FastInterp.Fuse.CollatzBignum
import LeanQbeTest.T.FastInterp.Fuse.WatchScan
import LeanQbeTest.T.FastInterp.Fuse.RulesAndAxioms

/-!
# Verification and Dispatch-Reduction Tests for Superinstruction Fusion (`FastInterpFuseTest`)

Thin aggregator importing the parallel-compiling shards under
`LeanQbeTest.T.FastInterp.Fuse.*`.
-/

set_option autoImplicit false
