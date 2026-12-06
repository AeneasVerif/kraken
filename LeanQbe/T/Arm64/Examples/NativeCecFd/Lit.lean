/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc0
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc1
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc2
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc3
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc4
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc5
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc6
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc7
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc8
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc9
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc10
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc11
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc12
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc13
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc14
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc15
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc16
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc17
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc18
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc19
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc20
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc21
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc22
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc23
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc24
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc25
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc0
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc1
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc2
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc3
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc4
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc5
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc6
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc7
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc8
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc9
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc10
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc11
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc12
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc13
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc14
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc15
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc16
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc17
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc18
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc19
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc20
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc21
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc22
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc23
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc24
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Enc25

/-!
# Pass-2 Literal Assembly for Arm64 `NativeCecFd` (`52` Shards)
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T.Arm64.AsmV2.ImageCheck

arm64_img_lit cecFdImg := cecFdMeta
  with
    [ enc0, enc1, enc2, enc3, enc4, enc5, enc6, enc7, enc8, enc9, enc10, enc11, enc12, enc13
    , enc14, enc15, enc16, enc17, enc18, enc19, enc20, enc21, enc22, enc23, enc24, enc25, enc26
    , enc27, enc28, enc29, enc30, enc31, enc32, enc33, enc34, enc35, enc36, enc37, enc38, enc39
    , enc40, enc41, enc42, enc43, enc44, enc45, enc46, enc47, enc48, enc49, enc50, enc51 ]
  exports ["cec_fd_check_bytes"]

end LeanQbe.T.Arm64.Examples.NativeCecFd
