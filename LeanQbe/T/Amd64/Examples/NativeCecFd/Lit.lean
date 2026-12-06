/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Sort0
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Sort1
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Sort2
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Sort3
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc0
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc1
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc2
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc3
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc4
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc5
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc6
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc7
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc8
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc9
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc10
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc11
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc12
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc13
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc14
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc15
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc16
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc17
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc18
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc19
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc20
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc21
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc22
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc23
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc24
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc25
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc26
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc27
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Sort0
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Sort1
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Sort2
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Sort3
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc2
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc3
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc4
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc5
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc6
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc7
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc8
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc9
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc10
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc11
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc12
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc13
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc14
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc15
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc16
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc17
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc18
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc19
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc20
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc21
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc22
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc23
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc24
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc25
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc26
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Enc27

/-!
# Pass-2 Literal Assembly for X64 `NativeCecFd` (`56` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_chain_sorted cecFdMetaSorted := cecFdMeta with [sort0, sort1, sort2, sort3]

x64_img_lit cecFdImg := cecFdMeta
  with
    [ enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat, enc4.rawNat, enc5.rawNat, enc6.rawNat
    , enc7.rawNat, enc8.rawNat, enc9.rawNat, enc10.rawNat, enc11.rawNat, enc12.rawNat
    , enc13.rawNat, enc14.rawNat, enc15.rawNat, enc16.rawNat, enc17.rawNat, enc18.rawNat
    , enc19.rawNat, enc20.rawNat, enc21.rawNat, enc22.rawNat, enc23.rawNat, enc24.rawNat
    , enc25.rawNat, enc26.rawNat, enc27.rawNat, enc28.rawNat, enc29.rawNat, enc30.rawNat
    , enc31.rawNat, enc32.rawNat, enc33.rawNat, enc34.rawNat, enc35.rawNat, enc36.rawNat
    , enc37.rawNat, enc38.rawNat, enc39.rawNat, enc40.rawNat, enc41.rawNat, enc42.rawNat
    , enc43.rawNat, enc44.rawNat, enc45.rawNat, enc46.rawNat, enc47.rawNat, enc48.rawNat
    , enc49.rawNat, enc50.rawNat, enc51.rawNat, enc52.rawNat, enc53.rawNat, enc54.rawNat
    , enc55.rawNat ]
  exports ["cec_fd_check_bytes"]

end LeanQbe.T.Amd64.Examples.NativeCecFd
