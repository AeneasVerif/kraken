/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.CheckBase
public import LeanQbe.T.Examples.Vibesat.Src.Cardinality
public import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.FlatLemmas

/-!
# Vibesat Host Relocation Shard `1` (`Cardinality` + `Search` + entry wrapper)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Vibesat.Src

@[expose] public section

/-- Top-level `.hdr`-only entry wrapper `vibesat_solve_bytes_wasm`. -/
abbrev fnVibesatSolveBytesWasm : Fn := Vibesat.Src.Search.fns[3]

/-- Top-level Wasm-carving entry function `vibesat_solve_bytes`. -/
abbrev fnVibesatSolveBytes : Fn := Vibesat.Src.Search.fns[4]

end

public section

theorem vibesat_card_relocChecked :
    fnsRelocChecked vibesatRelocCfg vibesatHostPhaseTbl vibesatHostNewHints
      Cardinality.fns = true := by
  t_kernel_rfl

theorem vibesat_search3_relocChecked :
    fnsRelocChecked vibesatRelocCfg vibesatHostPhaseTbl vibesatHostNewHints
      (Vibesat.Src.Search.fns.take 3) = true := by
  t_kernel_rfl

/-- Entry wrapper `vibesat_solve_bytes_wasm` passes `.hdr`-only `relocCheckEntry`. -/
theorem vibesat_solve_bytes_wasm_relocCheckEntry :
    fnVibesatSolveBytesWasm.relocCheckEntry vibesatRelocCfg vibesatEntryTbl.lookup .empty
      vibesatSolveBytesWasmSig = true := by
  t_kernel_rfl

end

end LeanQbe.T.Examples.Vibesat.DetReloc
