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
# Kissat Relocation Check Shard 08 (`Congruence` fns `16..38`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

def shard08Fns : List Fn := Congruence.fns.drop 16

def shard08Hints : Sym → BlockHints
  | "kissat_congruence_forward_subsume" =>
      ((((Trie.empty
        |>.insert 25 [kDataPtr, kScal, kScal, kScal, kScal])
        |>.insert 50 [kDataPtr, kScal, kScal])
        |>.insert 54 [kDataPtr, kScal, kScal])
        |>.insert 56 [kDataPtr, kScal, kScal])
  | "kissat_congruence_extract_ites" =>
      Trie.empty.insert 17 [kScal, kScal, kDataPtr, kDataPtr, kScal]
  | "kissat_congruence" =>
      ((((Trie.empty
        |>.insert 21 [kScal, .optPtrOff 2, kScal, kScal])
        |>.insert 31 [.optPtrOff 2, kScal])
        |>.insert 34 [.optPtrOff 2, kScal])
        |>.insert 35 [.optPtrOff 2, kScal])
  | _ => .empty

end

private theorem s08_0 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints (shard08Fns.take 3) = true := by
  t_kernel_rfl

private theorem s08_1 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((shard08Fns.drop 3).take 1) = true := by
  t_kernel_rfl

private theorem s08_2 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((shard08Fns.drop 4).take 3) = true := by
  t_kernel_rfl

private theorem s08_3 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((shard08Fns.drop 7).take 1) = true := by
  t_kernel_rfl

private theorem s08_4 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((shard08Fns.drop 8).take 4) = true := by
  t_kernel_rfl

private theorem s08_5 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((shard08Fns.drop 12).take 1) = true := by
  t_kernel_rfl

private theorem s08_6 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((shard08Fns.drop 13).take 4) = true := by
  t_kernel_rfl

private theorem s08_7 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((shard08Fns.drop 17).take 2) = true := by
  t_kernel_rfl

private theorem s08_8 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((shard08Fns.drop 19).take 1) = true := by
  t_kernel_rfl

private theorem s08_9 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints
      ((shard08Fns.drop 20).take 2) = true := by
  t_kernel_rfl

private theorem s08_10 :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints (shard08Fns.drop 22) = true := by
  t_kernel_rfl

public theorem shard08_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints shard08Fns = true :=
  fnsRelocChecked_take_drop 3 s08_0 <|
  fnsRelocChecked_drop_split 3 1 s08_1 <|
  fnsRelocChecked_drop_split 4 3 s08_2 <|
  fnsRelocChecked_drop_split 7 1 s08_3 <|
  fnsRelocChecked_drop_split 8 4 s08_4 <|
  fnsRelocChecked_drop_split 12 1 s08_5 <|
  fnsRelocChecked_drop_split 13 4 s08_6 <|
  fnsRelocChecked_drop_split 17 2 s08_7 <|
  fnsRelocChecked_drop_split 19 1 s08_8 <|
  fnsRelocChecked_drop_split 20 2 s08_9 s08_10

end LeanQbe.T.Examples.Kissat.DetReloc
