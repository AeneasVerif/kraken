/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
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
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepKissatCheck12 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg

public section


/-! ## Shard 07 -/

@[expose] def shard07Fns : List Fn := (Congruence.fns.take 16)

@[expose] def shard07Hints (_ : Sym) : ZSBlockHints := .empty

private theorem s07_0_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard07Hints
      ((Congruence.fns.take 16).take 7) = true := by
  t_kernel_rfl

private theorem s07_0_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard07Hints
      (((Congruence.fns.take 16).drop 7).take 7) = true := by
  t_kernel_rfl

private theorem s07_0_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard07Hints
      ((Congruence.fns.take 16).drop 14) = true := by
  t_kernel_rfl

private theorem s07_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard07Hints
      (Congruence.fns.take 16) = true :=
  zsFnsRelocChecked_take_drop 7 s07_0_0 <|
  zsFnsRelocChecked_drop_split 7 7 s07_0_1 s07_0_2

theorem shard07_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard07Hints shard07Fns = true :=
  s07_0

/-! ## Shard 08 -/

@[expose] def shard08Fns : List Fn := (Congruence.fns.drop 16)

@[expose] def shard08Hints : Sym → ZSBlockHints
  | "kissat_congruence_forward_subsume" =>
      ((((((Trie.empty
        |>.insert 25 [zsKDataPtr, zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 50 [zsKDataPtr, zsKScal, zsKScal])
        |>.insert 54 [zsKDataPtr, zsKScal, zsKScal])
        |>.insert 56 [zsKDataPtr, zsKScal, zsKScal])
        |>.insert 94 [.scal (.range 0 18446744073709551615 1), .scal (.range 0 4294967295 1)])
        |>.insert 95 [.scal (.range 0 18446744073709551615 1)])
  | "kissat_congruence_extract_ites" =>
      (((((Trie.empty
        |>.insert 17 [zsKScal, zsKScal, zsKDataPtr, zsKDataPtr, zsKScal])
        |>.insert 29 [.scal (.range 0 1 1)])
        |>.insert 37 [.scal (.range 0 4294967295 1), zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 38 [.scal (.range 0 4294967295 1), zsKScal, zsKScal, zsKScal])
        |>.insert 39 [.scal (.range 0 4294967295 1), zsKScal, zsKScal])
  | "kissat_congruence" =>
      ((((Trie.empty
        |>.insert 21 [zsKScal, .optPtrOff 2, zsKScal, zsKScal])
        |>.insert 31 [.optPtrOff 2, zsKScal])
        |>.insert 34 [.optPtrOff 2, zsKScal])
        |>.insert 35 [.optPtrOff 2, zsKScal])
  | _ => .empty

private theorem s08_0_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard08Hints
      ((Congruence.fns.drop 16).take 3) = true := by
  t_kernel_rfl

private theorem s08_0_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard08Hints
      (((Congruence.fns.drop 16).drop 3).take 4) = true := by
  t_kernel_rfl

private theorem s08_0_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard08Hints
      (((Congruence.fns.drop 16).drop 7).take 1) = true := by
  t_kernel_rfl

private theorem s08_0_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard08Hints
      (((Congruence.fns.drop 16).drop 8).take 4) = true := by
  t_kernel_rfl

private theorem s08_0_4 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard08Hints
      (((Congruence.fns.drop 16).drop 12).take 1) = true := by
  t_kernel_rfl

private theorem s08_0_5 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard08Hints
      (((Congruence.fns.drop 16).drop 13).take 7) = true := by
  t_kernel_rfl

private theorem s08_0_6 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard08Hints
      ((Congruence.fns.drop 16).drop 20) = true := by
  t_kernel_rfl

private theorem s08_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard08Hints
      (Congruence.fns.drop 16) = true :=
  zsFnsRelocChecked_take_drop 3 s08_0_0 <|
  zsFnsRelocChecked_drop_split 3 4 s08_0_1 <|
  zsFnsRelocChecked_drop_split 7 1 s08_0_2 <|
  zsFnsRelocChecked_drop_split 8 4 s08_0_3 <|
  zsFnsRelocChecked_drop_split 12 1 s08_0_4 <|
  zsFnsRelocChecked_drop_split 13 7 s08_0_5 s08_0_6

theorem shard08_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard08Hints shard08Fns = true :=
  s08_0

/-! ## Shard 09 -/

@[expose] def shard09Fns : List Fn := Sweep.fns

@[expose] def shard09Hints : Sym → ZSBlockHints
  | "kissat_sweep_substitute_literal" =>
      ((((((((Trie.empty
        |>.insert 2 [zsKDataPtr, zsKScal, zsKScal, zsKScal, zsKScal])
        |>.insert 8 [zsKDataPtr, zsKScal, .scal (.range 0 4294967295 1), zsKScal, zsKScal])
        |>.insert 9 [zsKDataPtr, zsKScal, .scal (.range 0 4294967295 1), zsKScal, zsKScal])
        |>.insert 12 [zsKDataPtr, zsKScal, .scal (.range 0 4294967295 1)])
        |>.insert 15 [zsKDataPtr, zsKScal, .scal (.range 0 4294967295 1)])
        |>.insert 16 [zsKDataPtr, zsKScal, .scal (.range 0 4294967295 1)])
        |>.insert 17 [zsKDataPtr, zsKScal, .scal (.range 0 4294967295 1)])
        |>.insert 18 [zsKDataPtr, zsKScal, .scal (.range 0 4294967295 1)])
  | _ => .empty

private theorem s09_0_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard09Hints (Sweep.fns.take 7) = true := by
  t_kernel_rfl

private theorem s09_0_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard09Hints
      ((Sweep.fns.drop 7).take 3) = true := by
  t_kernel_rfl

private theorem s09_0_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard09Hints
      ((Sweep.fns.drop 10).take 6) = true := by
  t_kernel_rfl

private theorem s09_0_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard09Hints (Sweep.fns.drop 16) = true := by
  t_kernel_rfl

private theorem s09_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard09Hints Sweep.fns = true :=
  zsFnsRelocChecked_take_drop 7 s09_0_0 <|
  zsFnsRelocChecked_drop_split 7 3 s09_0_1 <|
  zsFnsRelocChecked_drop_split 10 6 s09_0_2 s09_0_3

theorem shard09_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard09Hints shard09Fns = true :=
  s09_0

/-! ## Shard 10 -/

@[expose] def shard10Fns : List Fn := Forward.fns ++ Gates.fns ++ Definition.fns

@[expose] def shard10Hints (_ : Sym) : ZSBlockHints := .empty

private theorem s10_0_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints (Forward.fns.take 6) = true := by
  t_kernel_rfl

private theorem s10_0_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints (Forward.fns.drop 6) = true := by
  t_kernel_rfl

private theorem s10_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints Forward.fns = true :=
  zsFnsRelocChecked_take_drop 6 s10_0_0 s10_0_1

private theorem s10_1_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints (Gates.fns.take 7) = true := by
  t_kernel_rfl

private theorem s10_1_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints (Gates.fns.drop 7) = true := by
  t_kernel_rfl

private theorem s10_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints Gates.fns = true :=
  zsFnsRelocChecked_take_drop 7 s10_1_0 s10_1_1

private theorem s10_2_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints
      (Definition.fns.take 7) = true := by
  t_kernel_rfl

private theorem s10_2_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints
      ((Definition.fns.drop 7).take 4) = true := by
  t_kernel_rfl

private theorem s10_2_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints
      ((Definition.fns.drop 11).take 3) = true := by
  t_kernel_rfl

private theorem s10_2_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints
      (Definition.fns.drop 14) = true := by
  t_kernel_rfl

private theorem s10_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints Definition.fns = true :=
  zsFnsRelocChecked_take_drop 7 s10_2_0 <|
  zsFnsRelocChecked_drop_split 7 4 s10_2_1 <|
  zsFnsRelocChecked_drop_split 11 3 s10_2_2 s10_2_3

theorem shard10_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard10Hints shard10Fns = true :=
  zsFnsRelocChecked_append
    (zsFnsRelocChecked_append s10_0 s10_1)
    s10_2

/-! ## Shard 11 -/

@[expose] def shard11Fns : List Fn := Eliminate.fns ++ Factor.fns

@[expose] def shard11Hints (_ : Sym) : ZSBlockHints := .empty

private theorem s11_0_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints
      (Eliminate.fns.take 4) = true := by
  t_kernel_rfl

private theorem s11_0_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints
      ((Eliminate.fns.drop 4).take 4) = true := by
  t_kernel_rfl

private theorem s11_0_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints
      ((Eliminate.fns.drop 8).take 2) = true := by
  t_kernel_rfl

private theorem s11_0_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints
      (Eliminate.fns.drop 10) = true := by
  t_kernel_rfl

private theorem s11_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints Eliminate.fns = true :=
  zsFnsRelocChecked_take_drop 4 s11_0_0 <|
  zsFnsRelocChecked_drop_split 4 4 s11_0_1 <|
  zsFnsRelocChecked_drop_split 8 2 s11_0_2 s11_0_3

private theorem s11_1_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints (Factor.fns.take 7) = true := by
  t_kernel_rfl

private theorem s11_1_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints
      ((Factor.fns.drop 7).take 3) = true := by
  t_kernel_rfl

private theorem s11_1_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints
      ((Factor.fns.drop 10).take 1) = true := by
  t_kernel_rfl

private theorem s11_1_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints (Factor.fns.drop 11) = true := by
  t_kernel_rfl

private theorem s11_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints Factor.fns = true :=
  zsFnsRelocChecked_take_drop 7 s11_1_0 <|
  zsFnsRelocChecked_drop_split 7 3 s11_1_1 <|
  zsFnsRelocChecked_drop_split 10 1 s11_1_2 s11_1_3

theorem shard11_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard11Hints shard11Fns = true :=
  zsFnsRelocChecked_append s11_0 s11_1

/-! ## Shard 12 -/

@[expose] def searchPhaseFns : List Fn :=
  Search.fns.filter fun fn => (zsSigTableLookup kissatPhaseZSTbl fn.name).isEmpty == false

@[expose] def shard12Fns : List Fn := Reorder.fns ++ Probe.fns ++ Walk.fns ++ searchPhaseFns

@[expose] def shard12Hints (_ : Sym) : ZSBlockHints := .empty

@[expose] def fallbackFn12 : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

abbrev fnSolveBytesSeeded : Fn :=
  (Search.fns.find? (·.name == "kissat_solve_bytes_seeded")).getD fallbackFn12
abbrev fnSolveBytes : Fn :=
  (Search.fns.find? (·.name == "kissat_solve_bytes")).getD fallbackFn12

private theorem s12_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard12Hints Reorder.fns = true := by
  t_kernel_rfl

private theorem s12_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard12Hints Probe.fns = true := by
  t_kernel_rfl

private theorem s12_2_0 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard12Hints (Walk.fns.take 7) = true := by
  t_kernel_rfl

private theorem s12_2_1 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard12Hints
      ((Walk.fns.drop 7).take 6) = true := by
  t_kernel_rfl

private theorem s12_2_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard12Hints (Walk.fns.drop 13) = true := by
  t_kernel_rfl

private theorem s12_2 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard12Hints Walk.fns = true :=
  zsFnsRelocChecked_take_drop 7 s12_2_0 <|
  zsFnsRelocChecked_drop_split 7 6 s12_2_1 s12_2_2

private theorem s12_3 :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard12Hints searchPhaseFns = true := by
  t_kernel_rfl

theorem shard12_relocChecked :
    zsFnsRelocChecked kissatZSCfg kissatPhaseZSTbl shard12Hints shard12Fns = true :=
  zsFnsRelocChecked_append
    (zsFnsRelocChecked_append
      (zsFnsRelocChecked_append s12_0 s12_1)
      s12_2)
    s12_3

theorem solve_bytes_seeded_relocCheckEntry :
    zsFnRelocCheckEntry kissatZSCfg (zsSigTableLookup kissatEntryZSTbl) .empty
      (zsKmkSig [zsKInBase, .scal (.regCap 0 0), zsKWork, .scal (.baseCap 1 0), zsKScal,
        zsKScal] [zsKScal]) fnSolveBytesSeeded
      = true := by
  t_kernel_rfl

theorem solve_bytes_relocCheckEntry :
    zsFnRelocCheckEntry kissatZSCfg (zsSigTableLookup kissatEntryZSTbl) .empty
      (zsKmkSig [zsKInBase, .scal (.regCap 0 0), zsKWork, .scal (.baseCap 1 0),
        zsKScal] [zsKScal]) fnSolveBytes
      = true := by
  t_kernel_rfl

end



#assert_std3 shard07Fns
#assert_std3 shard07Hints
#assert_std3 shard07_relocChecked
#assert_std3 shard08Fns
#assert_std3 shard08Hints
#assert_std3 shard08_relocChecked
#assert_std3 shard09Fns
#assert_std3 shard09Hints
#assert_std3 shard09_relocChecked
#assert_std3 shard10Fns
#assert_std3 shard10Hints
#assert_std3 shard10_relocChecked
#assert_std3 shard11Fns
#assert_std3 shard11Hints
#assert_std3 shard11_relocChecked
#assert_std3 searchPhaseFns
#assert_std3 shard12Fns
#assert_std3 shard12Hints
#assert_std3 fallbackFn12
#assert_std3 fnSolveBytesSeeded
#assert_std3 fnSolveBytes
#assert_std3 shard12_relocChecked
#assert_std3 solve_bytes_seeded_relocCheckEntry
#assert_std3 solve_bytes_relocCheckEntry


end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12
