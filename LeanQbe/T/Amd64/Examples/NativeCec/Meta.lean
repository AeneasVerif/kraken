/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCec.Sketch
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch

/-!
# Global Metadata, Label Table & Sortedness for Amd64 `NativeCec` (`54` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta cecMeta :=
  [ sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15, sk16
  , sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31
  , sk32, sk33, sk34, sk35, sk36, sk37, sk38, sk39, sk40, sk41, sk42, sk43, sk44, sk45, sk46
  , sk47, sk48, sk49, sk50, sk51, sk52, sk53 ]
  exports ["cec_check_bytes"] deferSorted

x64_sorted_shard sort0 := cecMeta at 0 of 4
x64_sorted_shard sort1 := cecMeta at 1 of 4
x64_sorted_shard sort2 := cecMeta at 2 of 4
x64_sorted_shard sort3 := cecMeta at 3 of 4

x64_chain_sorted cecMetaSorted := cecMeta with [sort0, sort1, sort2, sort3]

end LeanQbe.T.Amd64.Examples.NativeCec
