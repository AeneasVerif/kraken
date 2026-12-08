/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch0
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch1
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch2
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch3
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch4
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch5
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch6
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch7
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch8
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch9
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch10
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch11
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch12
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch13
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch14
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch15
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch16
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch17
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch18
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch4
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch5
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch6
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch7
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch8
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch9
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch10
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch11
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch12
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch13
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch14
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch15
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch16
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch17
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Sketch18

/-! # Global Metadata & Label Table for Amd64 `NativeAriscaWasm` (`151` Shards) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_img_meta shippedAriscaMeta :=
  [ sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15, sk16
  , sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31, sk32
  , sk33, sk34, sk35, sk36, sk37, sk38, sk39, sk40, sk41, sk42, sk43, sk44, sk45, sk46, sk47, sk48
  , sk49, sk50, sk51, sk52, sk53, sk54, sk55, sk56, sk57, sk58, sk59, sk60, sk61, sk62, sk63, sk64
  , sk65, sk66, sk67, sk68, sk69, sk70, sk71, sk72, sk73, sk74, sk75, sk76, sk77, sk78, sk79, sk80
  , sk81, sk82, sk83, sk84, sk85, sk86, sk87, sk88, sk89, sk90, sk91, sk92, sk93, sk94, sk95, sk96
  , sk97, sk98, sk99, sk100, sk101, sk102, sk103, sk104, sk105, sk106, sk107, sk108, sk109, sk110
  , sk111, sk112, sk113, sk114, sk115, sk116, sk117, sk118, sk119, sk120, sk121, sk122, sk123
  , sk124, sk125, sk126, sk127, sk128, sk129, sk130, sk131, sk132, sk133, sk134, sk135, sk136
  , sk137, sk138, sk139, sk140, sk141, sk142, sk143, sk144, sk145, sk146, sk147, sk148, sk149
  , sk150 ]
  exports ["bv_solve_bytes_arisca_native"] deferSorted

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
