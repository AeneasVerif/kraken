/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond.Lit

/-! # Pass-3 Kernel Validation Shards `0..3` for `bwenSpectralCondImg` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard scChk0 :=
  dsSc_0 with scEnc0 on bwenSpectralCondImg using bwenSpectralCondMeta at 0
x64_check_shard scChk1 :=
  dsSc_1 with scEnc1 on bwenSpectralCondImg using bwenSpectralCondMeta at 1
x64_check_shard scChk2 :=
  dsSc_2 with scEnc2 on bwenSpectralCondImg using bwenSpectralCondMeta at 2
x64_check_shard scChk3 :=
  dsSc_3 with scEnc3 on bwenSpectralCondImg using bwenSpectralCondMeta at 3

end LeanQbe.T.Examples.NumOpt.Amd64.SpectralCond
