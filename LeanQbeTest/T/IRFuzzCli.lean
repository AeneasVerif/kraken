/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.IRFuzzDiffTest
meta import LeanQbeTest.T.IRFuzzDiffTest

/-!
# Standalone CLI Driver for `IRFuzzDiffTest` (`IRFuzzCli`)

Provides the `main` entrypoint for running `IRFuzz.DiffTest.main` with configurable seed count
via `lake env lean --run LeanQbeTest/T/IRFuzzCli.lean <count>`.
-/

set_option autoImplicit false

public def main (args : List String) : IO UInt32 :=
  LeanQbeTest.T.IRFuzz.DiffTest.main args
