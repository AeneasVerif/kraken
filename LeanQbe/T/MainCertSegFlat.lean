/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertFlat

/-!
# Staged Per-Pass `compileModuleFlat` Kernel Bridge Re-Export (`MainCertSegFlat`)

Thin compatibility re-export of `LeanQbe.T.MainCertFlat` (which houses `compileModule_of_flat_eq`,
BLD-2's sub-staged `earlyOptFlat` / `midStageFlat*` / `pathCondOptFlat*` / `condThreadPassFlat` /
`stagedMemLoadGather` / `lowerFlatFnPost_eq` kernel helpers, and `compileModuleFlat_{single,cons}`),
keeping `MainCertSeg` and downstream `Build/*` / `Claims/*` certificate consumers free of any
public dependency on `MainCertFlat`, `MainFlat`, or `OptFlat*`.
-/

set_option autoImplicit false
