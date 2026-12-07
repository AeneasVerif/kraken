/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.GrindCheckersACX64
import LeanQbe.T.Native.Std3GuardElab
meta import LeanQbeTest.T.GrindCheckersACX64
meta import LeanQbe.T.Native.Std3GuardElab

/-!
# Leaf Consumer & `std3` Verification Test for `LeanQbeTest.T.GrindCheckersACX64`
-/

set_option autoImplicit false

namespace LeanQbeTest.T.GrindCheckersACX64Test

open LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbeTest.T.GrindCheckersACX64

theorem ac_x64_spec_4k :
    acImg.Spec LeanQbe.T.Amd64.Native.byteSem (acDom 4096) "ac_check_bytes" (acAbi 4096) acPost :=
  ac_x64_spec 4096

theorem ac_x64_consistent_4k :
    ¬ QbeCallSpec acUnit "ac_check_bytes" (acAbi 4096) (acDom 4096) (fun _ _ => False) :=
  ac_x64_consistent (by decide)

assert_std3 ac_x64_spec_4k
assert_std3 ac_x64_consistent_4k

end LeanQbeTest.T.GrindCheckersACX64Test
