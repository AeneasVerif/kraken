/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.ByteSemRo
public import LeanQbeTest.T.Lk4fSfV2X64Emit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Sketch
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta
import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
import LeanQbeTest.T.Lk4fSfV2KissatImgSketch
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSfV2X64Emit
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
meta import LeanQbeTest.T.Lk4fSfV2KissatImgSketch
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Global Layout, Label Table & Sortedness for `1,345`-Fn V2 Kissat `RoCodeImage` (`95` Shards)
(`Lk4fSfV2KissatImgMeta`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2KissatImgMeta

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
open LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
open LeanQbeTest.T.Lk4fSfV2KissatImgSketch
open LeanQbeTest.T.Lk4fSfV2X64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2KissatImgMeta"

x64_ro_pack v2KissatPack :=
  [ skSf0, skSf1, skSf2, skSf3, skSf4, skSf5, skSf6, skSf7, skSf8, skSf9
  , skSf10, skSf11, skSf12, skSf13, skSf14, skSf15, skSf16, skSf17, skSf18, skSf19
  , skSf20, skSf21, skSf22
  , skV2Tc0, skV2Tc1, skV2Tc2, skV2Tc3, skV2Tc4, skV2Tc5, skV2Tc6, skV2Tc7, skV2Tc8, skV2Tc9
  , skV2Nb
  , skV2Ad0, skV2Ad1, skV2Ad2, skV2Ad3, skV2Ad4, skV2Ad5
  , NativeCec.sk0, NativeCec.sk1, NativeCec.sk2, NativeCec.sk3, NativeCec.sk4, NativeCec.sk5
  , NativeCec.sk6, NativeCec.sk7, NativeCec.sk8, NativeCec.sk9, NativeCec.sk10, NativeCec.sk11
  , NativeCec.sk12, NativeCec.sk13, NativeCec.sk14, NativeCec.sk15, NativeCec.sk16
  , NativeCec.sk17, NativeCec.sk18, NativeCec.sk19, NativeCec.sk20, NativeCec.sk21
  , NativeCec.sk22, NativeCec.sk23, NativeCec.sk24, NativeCec.sk25, NativeCec.sk26
  , NativeCec.sk27, NativeCec.sk28, NativeCec.sk29, NativeCec.sk30, NativeCec.sk31
  , NativeCec.sk32, NativeCec.sk33, NativeCec.sk34, NativeCec.sk35, NativeCec.sk36
  , NativeCec.sk37, NativeCec.sk38, NativeCec.sk39, NativeCec.sk40, NativeCec.sk41
  , NativeCec.sk42, NativeCec.sk43, NativeCec.sk44, NativeCec.sk45, NativeCec.sk46
  , NativeCec.sk47, NativeCec.sk48, NativeCec.sk49, NativeCec.sk50, NativeCec.sk51
  , NativeBvSolve.sk52, NativeBvSolve.sk53 ]
  exports lkSfV2RoExports rodata lkSfV2KissatRoDefs

x64_sketch_shard skV2KissatRo := v2KissatPack.roDirs

x64_img_meta v2KissatMeta :=
  [ skSf0, skSf1, skSf2, skSf3, skSf4, skSf5, skSf6, skSf7, skSf8, skSf9
  , skSf10, skSf11, skSf12, skSf13, skSf14, skSf15, skSf16, skSf17, skSf18, skSf19
  , skSf20, skSf21, skSf22
  , skV2Tc0, skV2Tc1, skV2Tc2, skV2Tc3, skV2Tc4, skV2Tc5, skV2Tc6, skV2Tc7, skV2Tc8, skV2Tc9
  , skV2Nb
  , skV2Ad0, skV2Ad1, skV2Ad2, skV2Ad3, skV2Ad4, skV2Ad5
  , NativeCec.sk0, NativeCec.sk1, NativeCec.sk2, NativeCec.sk3, NativeCec.sk4, NativeCec.sk5
  , NativeCec.sk6, NativeCec.sk7, NativeCec.sk8, NativeCec.sk9, NativeCec.sk10, NativeCec.sk11
  , NativeCec.sk12, NativeCec.sk13, NativeCec.sk14, NativeCec.sk15, NativeCec.sk16
  , NativeCec.sk17, NativeCec.sk18, NativeCec.sk19, NativeCec.sk20, NativeCec.sk21
  , NativeCec.sk22, NativeCec.sk23, NativeCec.sk24, NativeCec.sk25, NativeCec.sk26
  , NativeCec.sk27, NativeCec.sk28, NativeCec.sk29, NativeCec.sk30, NativeCec.sk31
  , NativeCec.sk32, NativeCec.sk33, NativeCec.sk34, NativeCec.sk35, NativeCec.sk36
  , NativeCec.sk37, NativeCec.sk38, NativeCec.sk39, NativeCec.sk40, NativeCec.sk41
  , NativeCec.sk42, NativeCec.sk43, NativeCec.sk44, NativeCec.sk45, NativeCec.sk46
  , NativeCec.sk47, NativeCec.sk48, NativeCec.sk49, NativeCec.sk50, NativeCec.sk51
  , NativeBvSolve.sk52, NativeBvSolve.sk53, skV2KissatRo ]
  exports v2KissatPack.allExports deferSorted

x64_sorted_shard sortV2_0 := v2KissatMeta at 0 of 12
x64_sorted_shard sortV2_1 := v2KissatMeta at 1 of 12
x64_sorted_shard sortV2_2 := v2KissatMeta at 2 of 12
x64_sorted_shard sortV2_3 := v2KissatMeta at 3 of 12
x64_sorted_shard sortV2_4 := v2KissatMeta at 4 of 12
x64_sorted_shard sortV2_5 := v2KissatMeta at 5 of 12
x64_sorted_shard sortV2_6 := v2KissatMeta at 6 of 12
x64_sorted_shard sortV2_7 := v2KissatMeta at 7 of 12
x64_sorted_shard sortV2_8 := v2KissatMeta at 8 of 12
x64_sorted_shard sortV2_9 := v2KissatMeta at 9 of 12
x64_sorted_shard sortV2_10 := v2KissatMeta at 10 of 12
x64_sorted_shard sortV2_11 := v2KissatMeta at 11 of 12

x64_chain_sorted v2KissatSorted := v2KissatMeta with
  [ sortV2_0, sortV2_1, sortV2_2, sortV2_3, sortV2_4, sortV2_5
  , sortV2_6, sortV2_7, sortV2_8, sortV2_9, sortV2_10, sortV2_11 ]

end LeanQbeTest.T.Lk4fSfV2KissatImgMeta
