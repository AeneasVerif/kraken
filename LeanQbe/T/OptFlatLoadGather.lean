/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatLoadGatherCore
public import LeanQbe.T.OptFlatCfg

/-!
# Little-Endian Multi-Byte Load-Gather Coalescing (`OptFlatLoadGather`)

Native `TFlat → TFlat` entry points (`loadGatherFlat`, `loadGatherFlatFn`) composing
`OptFlatLoadGatherCore.loadGatherCoreFlat` with `OptFlatCfg.dceWithFlat true true` to eliminate
dead `loadub` and shift/mask/or chains after coalescing contiguous little-endian byte gathers.

Soundness (`loadGatherFlat_tflatPass`) lives in `LeanQbe.T.OptFlatLoadGatherLemmas`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace OptFlatLoadGather

open OptFlatPlanKit

/-- Verified little-endian multi-byte load-gather coalescing pass (`loadGatherCoreFlat` +
`OptFlatCfg.dceWithFlat true true`, returning `tf` unchanged when no gather is rewritten). -/
def loadGatherFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let (_, plan, anyRw) := planLoadGather as.length .empty .empty tf
  if anyRw then
    let initEnv := insertFreshWith (fun _ _ o => o) 0 0 as .empty
    let tf' := loadGatherSweepFlat as.length as.length .empty .empty plan tf initEnv
    OptFlatCfg.dceWithFlat true true as tf'
  else tf

/-- `TFlatFn` wrapper for `loadGatherFlat`. -/
def loadGatherFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, loadGatherFlat f.as f.body⟩

end OptFlatLoadGather
end LeanQbe.T
