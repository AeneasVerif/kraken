/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.ByteSemRo
public import LeanQbeTest.T.Lk4fSingleFileRoSpec
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbeTest.T.Lk4fSingleFileRoSpec
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch1
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Global Layout, Label Table & Sortedness for `899`-Fn SingleFile `RoCodeImage` (`44` Shards)
(`Lk4fSingleFileSfImgMeta`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileSfImgMeta

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
open LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
open LeanQbeTest.T.Lk4fSingleFileKissatImgSketch1

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileSfImgMeta"

x64_ro_pack sf899Pack :=
  [ skSf0, skSf1, skSf2, skSf3, skSf4, skSf5, skSf6, skSf7, skSf8, skSf9
  , skSf10, skSf11, skSf12, skSf13, skSf14, skSf15, skSf16, skSf17, skSf18, skSf19
  , skSf20, skSf21, skSf22, skSf23, skSf24, skSf25, skSf26, skSf27, skSf28, skSf29
  , skSf30, skSf31, skSf32, skSf33, skSf34, skSf35, skSf36, skSf37, skSf38, skSf39
  , skSf40, skSf41, skSf42 ]
  exports lkSfRoExports rodata []

x64_sketch_shard skSfRo := sf899Pack.roDirs

x64_img_meta sf899Meta :=
  [ skSf0, skSf1, skSf2, skSf3, skSf4, skSf5, skSf6, skSf7, skSf8, skSf9
  , skSf10, skSf11, skSf12, skSf13, skSf14, skSf15, skSf16, skSf17, skSf18, skSf19
  , skSf20, skSf21, skSf22, skSf23, skSf24, skSf25, skSf26, skSf27, skSf28, skSf29
  , skSf30, skSf31, skSf32, skSf33, skSf34, skSf35, skSf36, skSf37, skSf38, skSf39
  , skSf40, skSf41, skSf42, skSfRo ]
  exports sf899Pack.allExports deferSorted

x64_sorted_shard sortSf0 := sf899Meta at 0 of 8
x64_sorted_shard sortSf1 := sf899Meta at 1 of 8
x64_sorted_shard sortSf2 := sf899Meta at 2 of 8
x64_sorted_shard sortSf3 := sf899Meta at 3 of 8
x64_sorted_shard sortSf4 := sf899Meta at 4 of 8
x64_sorted_shard sortSf5 := sf899Meta at 5 of 8
x64_sorted_shard sortSf6 := sf899Meta at 6 of 8
x64_sorted_shard sortSf7 := sf899Meta at 7 of 8

x64_chain_sorted sf899Sorted := sf899Meta with
  [sortSf0, sortSf1, sortSf2, sortSf3, sortSf4, sortSf5, sortSf6, sortSf7]

end LeanQbeTest.T.Lk4fSingleFileSfImgMeta
