/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
public import LeanQbe.T.Examples.Kissat.Src.Congruence
import LeanQbe.T.FlatLemmas

/-!
# Kissat Relocation Check Shard 08 (`Congruence`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

public section

@[expose] def shard08Fns : List Fn := (Congruence.fns.drop 16)

@[expose] def shard08Hints : Sym → BlockHints
  | "kissat_congruence_forward_subsume" =>
      ((((((((Trie.empty
        |>.insert 25 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 47 [kScal, kScal, .scal (.range 0 4294967295 1), kScal, kScal])
        |>.insert 50 [kDataPtr, kScal, kScal])
        |>.insert 54 [kDataPtr, kScal, kScal])
        |>.insert 56 [kDataPtr, kScal, kScal])
        |>.insert 57 [.scal (.range 0 4294967295 1), kScal])
        |>.insert 93 [.scal (.range 0 18446744073709551615 1), .scal (.range 0 4294967295 1)])
        |>.insert 94 [.scal (.range 0 18446744073709551615 1)])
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

end

end LeanQbe.T.Examples.Kissat.DetReloc
