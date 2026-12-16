/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Sketch
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks

/-!
# Global Metadata, Label Table & Sortedness for Amd64 `NativeBvSolve` (`54` Shards)

Reuses `NativeCec.sk0..sk51` (`49` Kissat + `3` Bitblast Core shards) verbatim and sketches only
`ds52` (`bv_solve_bytes`) and `ds53` (`bv_solve_bytes_buf`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeBvSolve

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk52 := ds52
x64_sketch_shard sk53 := ds53

x64_img_meta bvSolveMeta :=
  [ NativeCec.sk0, NativeCec.sk1, NativeCec.sk2, NativeCec.sk3, NativeCec.sk4, NativeCec.sk5
  , NativeCec.sk6, NativeCec.sk7, NativeCec.sk8, NativeCec.sk9, NativeCec.sk10, NativeCec.sk11
  , NativeCec.sk12, NativeCec.sk13, NativeCec.sk14, NativeCec.sk15, NativeCec.sk16, NativeCec.sk17
  , NativeCec.sk18, NativeCec.sk19, NativeCec.sk20, NativeCec.sk21, NativeCec.sk22, NativeCec.sk23
  , NativeCec.sk24, NativeCec.sk25, NativeCec.sk26, NativeCec.sk27, NativeCec.sk28, NativeCec.sk29
  , NativeCec.sk30, NativeCec.sk31, NativeCec.sk32, NativeCec.sk33, NativeCec.sk34, NativeCec.sk35
  , NativeCec.sk36, NativeCec.sk37, NativeCec.sk38, NativeCec.sk39, NativeCec.sk40, NativeCec.sk41
  , NativeCec.sk42, NativeCec.sk43, NativeCec.sk44, NativeCec.sk45, NativeCec.sk46, NativeCec.sk47
  , NativeCec.sk48, NativeCec.sk49, NativeCec.sk50, NativeCec.sk51, sk52, sk53 ]
  exports ["bv_solve_bytes_buf"] deferSorted

x64_sorted_shard sort0 := bvSolveMeta at 0 of 4
x64_sorted_shard sort1 := bvSolveMeta at 1 of 4
x64_sorted_shard sort2 := bvSolveMeta at 2 of 4
x64_sorted_shard sort3 := bvSolveMeta at 3 of 4

x64_chain_sorted bvSolveMetaSorted := bvSolveMeta with [sort0, sort1, sort2, sort3]

end LeanQbe.T.Amd64.Examples.NativeBvSolve
