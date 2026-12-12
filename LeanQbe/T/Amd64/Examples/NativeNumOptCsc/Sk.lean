/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Cert

/-! # Pass-1 Sketch, `abiClean`, & `noBareRelLabelProg` for `dsCsc0..dsCsc2` (`NativeNumOptCsc`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptCsc

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

x64_sketch_shard skCsc0 := dsCsc0
public theorem abiClean_dsCsc0 : abiClean dsCsc0 = true := by t_kernel_rfl
public theorem noBareRel_dsCsc0 : noBareRelLabelProg dsCsc0 = true := by t_kernel_rfl

x64_sketch_shard skCsc1 := dsCsc1
public theorem abiClean_dsCsc1 : abiClean dsCsc1 = true := by t_kernel_rfl
public theorem noBareRel_dsCsc1 : noBareRelLabelProg dsCsc1 = true := by t_kernel_rfl

x64_sketch_shard skCsc2 := dsCsc2
public theorem abiClean_dsCsc2 : abiClean dsCsc2 = true := by t_kernel_rfl
public theorem noBareRel_dsCsc2 : noBareRelLabelProg dsCsc2 = true := by t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeNumOptCsc
