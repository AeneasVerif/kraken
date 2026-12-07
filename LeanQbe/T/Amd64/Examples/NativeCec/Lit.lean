/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCec.Meta
import LeanQbe.T.Amd64.Examples.NativeCec.Sort0
import LeanQbe.T.Amd64.Examples.NativeCec.Sort1
import LeanQbe.T.Amd64.Examples.NativeCec.Sort2
import LeanQbe.T.Amd64.Examples.NativeCec.Sort3
import LeanQbe.T.Amd64.Examples.NativeCec.Enc0
import LeanQbe.T.Amd64.Examples.NativeCec.Enc1
import LeanQbe.T.Amd64.Examples.NativeCec.Enc2
import LeanQbe.T.Amd64.Examples.NativeCec.Enc3
import LeanQbe.T.Amd64.Examples.NativeCec.Enc4
import LeanQbe.T.Amd64.Examples.NativeCec.Enc5
import LeanQbe.T.Amd64.Examples.NativeCec.Enc6
import LeanQbe.T.Amd64.Examples.NativeCec.Enc7
import LeanQbe.T.Amd64.Examples.NativeCec.Enc8
import LeanQbe.T.Amd64.Examples.NativeCec.Enc9
import LeanQbe.T.Amd64.Examples.NativeCec.Enc10
import LeanQbe.T.Amd64.Examples.NativeCec.Enc11
import LeanQbe.T.Amd64.Examples.NativeCec.Enc12
import LeanQbe.T.Amd64.Examples.NativeCec.Enc13
import LeanQbe.T.Amd64.Examples.NativeCec.Enc14
import LeanQbe.T.Amd64.Examples.NativeCec.Enc15
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sort0
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sort1
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sort2
meta import LeanQbe.T.Amd64.Examples.NativeCec.Sort3
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc2
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc3
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc4
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc5
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc6
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc7
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc8
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc9
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc10
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc11
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc12
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc13
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc14
meta import LeanQbe.T.Amd64.Examples.NativeCec.Enc15

/-!
# Pass-2 Literal Assembly for X64 `NativeCec` (`54` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_chain_sorted cecMetaSorted := cecMeta with [sort0, sort1, sort2, sort3]

x64_img_lit cecImg := cecMeta
  with
    [ enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat, enc4.rawNat, enc5.rawNat, enc6.rawNat
    , enc7.rawNat, enc8.rawNat, enc9.rawNat, enc10.rawNat, enc11.rawNat, enc12.rawNat
    , enc13.rawNat, enc14.rawNat, enc15.rawNat, enc16.rawNat, enc17.rawNat, enc18.rawNat
    , enc19.rawNat, enc20.rawNat, enc21.rawNat, enc22.rawNat, enc23.rawNat, enc24.rawNat
    , enc25.rawNat, enc26.rawNat, enc27.rawNat, enc28.rawNat, enc29.rawNat, enc30.rawNat
    , enc31.rawNat, enc32.rawNat, enc33.rawNat, enc34.rawNat, enc35.rawNat, enc36.rawNat
    , enc37.rawNat, enc38.rawNat, enc39.rawNat, enc40.rawNat, enc41.rawNat, enc42.rawNat
    , enc43.rawNat, enc44.rawNat, enc45.rawNat, enc46.rawNat, enc47.rawNat, enc48.rawNat
    , enc49.rawNat, enc50.rawNat, enc51.rawNat, enc52.rawNat, enc53.rawNat ]
  exports ["cec_check_bytes"]

end LeanQbe.T.Amd64.Examples.NativeCec
