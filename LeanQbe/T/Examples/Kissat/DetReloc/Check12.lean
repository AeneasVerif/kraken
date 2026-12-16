/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Src.Walk
public import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shards 07..12
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

/-! ## Shard 07 -/

@[expose] def shard07Fns : List Fn := (Congruence.fns.take 16)

@[expose] def shard07Hints (_ : Sym) : BlockHints := .empty

private theorem s07_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      ((Congruence.fns.take 16).take 7) = true := by
  t_kernel_rfl

private theorem s07_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      (((Congruence.fns.take 16).drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s07_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      ((Congruence.fns.take 16).drop 14) = true := by
  t_kernel_rfl

private theorem s07_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints
      (Congruence.fns.take 16) = true :=
  fnsRelocChecked_take_drop 7 s07_0_0 <|
  fnsRelocChecked_drop_split 7 7 s07_0_1 s07_0_2

theorem shard07_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard07Hints shard07Fns = true :=
  s07_0

/-! ## Shard 08 -/

@[expose] def shard08Fns : List Fn := (Congruence.fns.drop 16)

@[expose] def shard08Hints : Sym → BlockHints
  | "kissat_congruence_forward_subsume" =>
      ((((((Trie.empty
        |>.insert 25 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 50 [kDataPtr, kScal, kScal])
        |>.insert 54 [kDataPtr, kScal, kScal])
        |>.insert 56 [kDataPtr, kScal, kScal])
        |>.insert 94 [.scal (.range 0 18446744073709551615 1), .scal (.range 0 4294967295 1)])
        |>.insert 95 [.scal (.range 0 18446744073709551615 1)])
  | "kissat_congruence_extract_ites" =>
      (((((Trie.empty
        |>.insert 17 [kScal, kScal, kDataPtr, kDataPtr, kScal])
        |>.insert 29 [.scal (.range 0 1 1)])
        |>.insert 37 [.scal (.range 0 4294967295 1), kScal, kScal, kScal, kScal])
        |>.insert 38 [.scal (.range 0 4294967295 1), kScal, kScal, kScal])
        |>.insert 39 [.scal (.range 0 4294967295 1), kScal, kScal])
  | "kissat_congruence" =>
      ((((Trie.empty
        |>.insert 21 [kScal, .optPtrOff 2, kScal, kScal])
        |>.insert 31 [.optPtrOff 2, kScal])
        |>.insert 34 [.optPtrOff 2, kScal])
        |>.insert 35 [.optPtrOff 2, kScal])
  | _ => .empty

private theorem s08_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((Congruence.fns.drop 16).take 3) = true := by
  t_kernel_rfl

private theorem s08_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (((Congruence.fns.drop 16).drop 3).take 4) = true := by
  t_kernel_rfl

private theorem s08_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (((Congruence.fns.drop 16).drop 7).take 1) = true := by
  t_kernel_rfl

private theorem s08_0_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (((Congruence.fns.drop 16).drop 8).take 4) = true := by
  t_kernel_rfl

private theorem s08_0_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (((Congruence.fns.drop 16).drop 12).take 1) = true := by
  t_kernel_rfl

private theorem s08_0_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (((Congruence.fns.drop 16).drop 13).take 7) = true := by
  t_kernel_rfl

private theorem s08_0_6 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((Congruence.fns.drop 16).drop 20) = true := by
  t_kernel_rfl

private theorem s08_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      (Congruence.fns.drop 16) = true :=
  fnsRelocChecked_take_drop 3 s08_0_0 <|
  fnsRelocChecked_drop_split 3 4 s08_0_1 <|
  fnsRelocChecked_drop_split 7 1 s08_0_2 <|
  fnsRelocChecked_drop_split 8 4 s08_0_3 <|
  fnsRelocChecked_drop_split 12 1 s08_0_4 <|
  fnsRelocChecked_drop_split 13 7 s08_0_5 s08_0_6

theorem shard08_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints shard08Fns = true :=
  s08_0

/-! ## Shard 09 -/

@[expose] def shard09Fns : List Fn := Sweep.fns

@[expose] def shard09Hints : Sym → BlockHints
  | "kissat_sweep_substitute_literal" =>
      ((((((((Trie.empty
        |>.insert 2 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 8 [kDataPtr, kScal, .scal (.range 0 4294967295 1), kScal, kScal])
        |>.insert 9 [kDataPtr, kScal, .scal (.range 0 4294967295 1), kScal, kScal])
        |>.insert 12 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
        |>.insert 15 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
        |>.insert 16 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
        |>.insert 17 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
        |>.insert 18 [kDataPtr, kScal, .scal (.range 0 4294967295 1)])
  | _ => .empty

private theorem s09_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints (Sweep.fns.take 7) = true := by
  t_kernel_rfl

private theorem s09_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      ((Sweep.fns.drop 7).take 3) = true := by
  t_kernel_rfl

private theorem s09_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints
      ((Sweep.fns.drop 10).take 6) = true := by
  t_kernel_rfl

private theorem s09_0_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints (Sweep.fns.drop 16) = true := by
  t_kernel_rfl

private theorem s09_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints Sweep.fns = true :=
  fnsRelocChecked_take_drop 7 s09_0_0 <|
  fnsRelocChecked_drop_split 7 3 s09_0_1 <|
  fnsRelocChecked_drop_split 10 6 s09_0_2 s09_0_3

theorem shard09_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard09Hints shard09Fns = true :=
  s09_0

/-! ## Shard 10 -/

@[expose] def shard10Fns : List Fn := Forward.fns ++ Gates.fns ++ Definition.fns

@[expose] def shard10Hints (_ : Sym) : BlockHints := .empty

private theorem s10_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Forward.fns.take 6) = true := by
  t_kernel_rfl

private theorem s10_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Forward.fns.drop 6) = true := by
  t_kernel_rfl

private theorem s10_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints Forward.fns = true :=
  fnsRelocChecked_take_drop 6 s10_0_0 s10_0_1

private theorem s10_1_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Gates.fns.take 7) = true := by
  t_kernel_rfl

private theorem s10_1_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints (Gates.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s10_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints Gates.fns = true :=
  fnsRelocChecked_take_drop 7 s10_1_0 s10_1_1

private theorem s10_2_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (Definition.fns.take 7) = true := by
  t_kernel_rfl

private theorem s10_2_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      ((Definition.fns.drop 7).take 4) = true := by
  t_kernel_rfl

private theorem s10_2_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      ((Definition.fns.drop 11).take 3) = true := by
  t_kernel_rfl

private theorem s10_2_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints
      (Definition.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s10_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints Definition.fns = true :=
  fnsRelocChecked_take_drop 7 s10_2_0 <|
  fnsRelocChecked_drop_split 7 4 s10_2_1 <|
  fnsRelocChecked_drop_split 11 3 s10_2_2 s10_2_3

theorem shard10_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints shard10Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append s10_0 s10_1)
    s10_2

/-! ## Shard 11 -/

@[expose] def shard11Fns : List Fn := Eliminate.fns ++ Factor.fns

@[expose] def shard11Hints (_ : Sym) : BlockHints := .empty

private theorem s11_0_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (Eliminate.fns.take 4) = true := by
  t_kernel_rfl

private theorem s11_0_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Eliminate.fns.drop 4).take 4) = true := by
  t_kernel_rfl

private theorem s11_0_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Eliminate.fns.drop 8).take 2) = true := by
  t_kernel_rfl

private theorem s11_0_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      (Eliminate.fns.drop 10) = true := by
  t_kernel_rfl

private theorem s11_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints Eliminate.fns = true :=
  fnsRelocChecked_take_drop 4 s11_0_0 <|
  fnsRelocChecked_drop_split 4 4 s11_0_1 <|
  fnsRelocChecked_drop_split 8 2 s11_0_2 s11_0_3

private theorem s11_1_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints (Factor.fns.take 7) = true := by
  t_kernel_rfl

private theorem s11_1_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Factor.fns.drop 7).take 3) = true := by
  t_kernel_rfl

private theorem s11_1_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints
      ((Factor.fns.drop 10).take 1) = true := by
  t_kernel_rfl

private theorem s11_1_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints (Factor.fns.drop 11) = true := by
  t_kernel_rfl

private theorem s11_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints Factor.fns = true :=
  fnsRelocChecked_take_drop 7 s11_1_0 <|
  fnsRelocChecked_drop_split 7 3 s11_1_1 <|
  fnsRelocChecked_drop_split 10 1 s11_1_2 s11_1_3

theorem shard11_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard11Hints shard11Fns = true :=
  fnsRelocChecked_append s11_0 s11_1

/-! ## Shard 12 -/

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
