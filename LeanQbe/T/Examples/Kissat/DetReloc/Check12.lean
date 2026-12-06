/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Det.RelocSlice
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Src.Walk
public import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 12 (`Reorder`, `Probe`, `Walk`, `Search`)

Also certifies both top-level `.hdr`-only entry wrappers (`kissat_solve_bytes_seeded`,
`kissat_solve_bytes`) via `Fn.relocCheckEntry` (`t_kernel_rfl`, `.empty` hints).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def searchPhaseFns : List Fn :=
  Search.fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome

def shard12Fns : List Fn := Reorder.fns ++ Probe.fns ++ Walk.fns ++ searchPhaseFns

def shard12Hints (_ : Sym) : BlockHints := .empty

abbrev fnSolveBytesSeeded : Fn := findFnByName Search.fns "kissat_solve_bytes_seeded"
abbrev fnSolveBytes : Fn := findFnByName Search.fns "kissat_solve_bytes"

end

private theorem s12_reorder :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints Reorder.fns = true := by
  t_kernel_rfl

private theorem s12_probe :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints Probe.fns = true := by
  t_kernel_rfl

private theorem s12_walk_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints
      (slicePart 2 0 Walk.fns) = true := by
  t_kernel_rfl

private theorem s12_walk_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints
      (slicePart 2 1 Walk.fns) = true := by
  t_kernel_rfl

private theorem s12_search :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints searchPhaseFns = true := by
  t_kernel_rfl

public theorem shard12_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints shard12Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append s12_reorder s12_probe)
      (fnsRelocChecked_parts2 s12_walk_0 s12_walk_1))
    s12_search

public theorem solve_bytes_seeded_relocCheckEntry :
    fnSolveBytesSeeded.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal, kScal]
        [kScal]) = true := by
  t_kernel_rfl

public theorem solve_bytes_relocCheckEntry :
    fnSolveBytes.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal]
        [kScal]) = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Kissat.DetReloc
