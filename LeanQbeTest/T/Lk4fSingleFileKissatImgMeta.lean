/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.ByteSemRo
public import LeanQbeTest.T.Lk4fSingleFileKissatImgNb
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Sketch
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta
import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Meta
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgNb
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
meta import LeanQbeTest.T.Lk4fSingleFileKissatImgSketch1
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Global Layout, Label Table & Sortedness for `1,398`-Fn Kissat `RoCodeImage` (`99` Shards)
(`Lk4fSingleFileKissatImgMeta`)

Reuses all `44` SingleFile + NativeBinCb sketches (`skSf0..42`, `skNb`) AND all `54` pre-sketched
Kissat/Bitblast shards (`NativeCec.sk0..51`, `NativeBvSolve.sk52..53`) verbatim, packs the
`.data.rel.ro` dispatch table (`kissatTableRoDefs`), and verifies global label-table sortedness
across `12` slices.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileKissatImgMeta

open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Examples
open LeanQbeTest.T.Lk4fSingleFileRoImgExistElab
open LeanQbeTest.T.Lk4fSingleFileKissatImgNb
open LeanQbeTest.T.Lk4fSingleFileKissatImgSketch0
open LeanQbeTest.T.Lk4fSingleFileKissatImgSketch1

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileKissatImgMeta"

x64_ro_pack kissatPack :=
  [ skSf0, skSf1, skSf2, skSf3, skSf4, skSf5, skSf6, skSf7, skSf8, skSf9
  , skSf10, skSf11, skSf12, skSf13, skSf14, skSf15, skSf16, skSf17, skSf18, skSf19
  , skSf20, skSf21, skSf22, skSf23, skSf24, skSf25, skSf26, skSf27, skSf28, skSf29
  , skSf30, skSf31, skSf32, skSf33, skSf34, skSf35, skSf36, skSf37, skSf38, skSf39
  , skSf40, skSf41, skSf42, skNb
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
  exports kissatRoExports rodata kissatTableRoDefs

x64_sketch_shard skKissatRo := kissatPack.roDirs

x64_img_meta kissatMeta :=
  [ skSf0, skSf1, skSf2, skSf3, skSf4, skSf5, skSf6, skSf7, skSf8, skSf9
  , skSf10, skSf11, skSf12, skSf13, skSf14, skSf15, skSf16, skSf17, skSf18, skSf19
  , skSf20, skSf21, skSf22, skSf23, skSf24, skSf25, skSf26, skSf27, skSf28, skSf29
  , skSf30, skSf31, skSf32, skSf33, skSf34, skSf35, skSf36, skSf37, skSf38, skSf39
  , skSf40, skSf41, skSf42, skNb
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
  , NativeBvSolve.sk52, NativeBvSolve.sk53, skKissatRo ]
  exports kissatPack.allExports deferSorted

x64_sorted_shard sortK0 := kissatMeta at 0 of 12
x64_sorted_shard sortK1 := kissatMeta at 1 of 12
x64_sorted_shard sortK2 := kissatMeta at 2 of 12
x64_sorted_shard sortK3 := kissatMeta at 3 of 12
x64_sorted_shard sortK4 := kissatMeta at 4 of 12
x64_sorted_shard sortK5 := kissatMeta at 5 of 12
x64_sorted_shard sortK6 := kissatMeta at 6 of 12
x64_sorted_shard sortK7 := kissatMeta at 7 of 12
x64_sorted_shard sortK8 := kissatMeta at 8 of 12
x64_sorted_shard sortK9 := kissatMeta at 9 of 12
x64_sorted_shard sortK10 := kissatMeta at 10 of 12
x64_sorted_shard sortK11 := kissatMeta at 11 of 12

x64_chain_sorted kissatSorted := kissatMeta with
  [ sortK0, sortK1, sortK2, sortK3, sortK4, sortK5
  , sortK6, sortK7, sortK8, sortK9, sortK10, sortK11 ]

end LeanQbeTest.T.Lk4fSingleFileKissatImgMeta
