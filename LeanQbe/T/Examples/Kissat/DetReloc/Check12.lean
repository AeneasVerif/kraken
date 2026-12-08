/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Src.Walk
public import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 12 (`Reorder`, `Probe`, `Walk`, `Search`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

@[expose] def searchPhaseFns : List Fn :=
  Search.fns.filter fun fn => (kissatPhaseTbl.lookup fn.name).isSome

@[expose] def shard12Fns : List Fn := Reorder.fns ++ Probe.fns ++ Walk.fns ++ searchPhaseFns

@[expose] def shard12Hints (_ : Sym) : BlockHints := .empty

@[expose] def fallbackFn12 : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

abbrev fnSolveBytesSeeded : Fn :=
  (Search.fns.find? (·.name == "kissat_solve_bytes_seeded")).getD fallbackFn12
abbrev fnSolveBytes : Fn :=
  (Search.fns.find? (·.name == "kissat_solve_bytes")).getD fallbackFn12

private theorem s12_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints Reorder.fns = true := by
  t_kernel_rfl

private theorem s12_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints Probe.fns = true := by
  t_kernel_rfl

private theorem s12_2_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints (Walk.fns.take 7) = true := by
  t_kernel_rfl

private theorem s12_2_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints
      ((Walk.fns.drop 7).take 6) = true := by
  t_kernel_rfl

private theorem s12_2_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints (Walk.fns.drop 13) = true := by
  t_kernel_rfl

private theorem s12_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints Walk.fns = true :=
  fnsRelocChecked_take_drop 7 s12_2_0 <|
  fnsRelocChecked_drop_split 7 6 s12_2_1 s12_2_2

private theorem s12_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints searchPhaseFns = true := by
  t_kernel_rfl

theorem shard12_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard12Hints shard12Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append s12_0 s12_1)
      s12_2)
    s12_3

theorem solve_bytes_seeded_relocCheckEntry :
    fnSolveBytesSeeded.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal, kScal] [kScal])
      = true := by
  t_kernel_rfl

theorem solve_bytes_relocCheckEntry :
    fnSolveBytes.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal] [kScal])
      = true := by
  t_kernel_rfl

end

end LeanQbe.T.Examples.Kissat.DetReloc
