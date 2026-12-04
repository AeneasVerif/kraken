/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCec.Sketch0
public import LeanQbe.T.Amd64.Examples.NativeCec.Sketch1
public import LeanQbe.T.Amd64.Examples.NativeCec.Sketch2
public import LeanQbe.T.Amd64.Examples.NativeCec.Sketch3
public import LeanQbe.T.Amd64.Examples.NativeCec.Sketch4
public import LeanQbe.T.Amd64.Examples.NativeCec.Sketch5
public import LeanQbe.T.Amd64.Examples.NativeCec.Sketch6
public import LeanQbe.T.Amd64.Examples.NativeCec.Sketch7
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Sketch8
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch0
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch1
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch2
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch3
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch4
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch5
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch6
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sketch7
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Sketch8

/-!
# Global Metadata & Label Table for Amd64 `NativeCecFd` (`56` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta cecFdMeta :=
  [ NativeCec.sk0, NativeCec.sk1, NativeCec.sk2, NativeCec.sk3, NativeCec.sk4, NativeCec.sk5
  , NativeCec.sk6, NativeCec.sk7, NativeCec.sk8, NativeCec.sk9, NativeCec.sk10, NativeCec.sk11
  , NativeCec.sk12, NativeCec.sk13, NativeCec.sk14, NativeCec.sk15, NativeCec.sk16, NativeCec.sk17
  , NativeCec.sk18, NativeCec.sk19, NativeCec.sk20, NativeCec.sk21, NativeCec.sk22, NativeCec.sk23
  , NativeCec.sk24, NativeCec.sk25, NativeCec.sk26, NativeCec.sk27, NativeCec.sk28, NativeCec.sk29
  , NativeCec.sk30, NativeCec.sk31, NativeCec.sk32, NativeCec.sk33, NativeCec.sk34, NativeCec.sk35
  , NativeCec.sk36, NativeCec.sk37, NativeCec.sk38, NativeCec.sk39, NativeCec.sk40, NativeCec.sk41
  , NativeCec.sk42, NativeCec.sk43, NativeCec.sk44, NativeCec.sk45, NativeCec.sk46, NativeCec.sk47
  , NativeCec.sk48, NativeCec.sk49, NativeCec.sk50, NativeCec.sk51, NativeCec.sk52, NativeCec.sk53
  , sk54, sk55 ]
  exports ["cec_fd_check_bytes"] deferSorted

end LeanQbe.T.Amd64.Examples.NativeCecFd
