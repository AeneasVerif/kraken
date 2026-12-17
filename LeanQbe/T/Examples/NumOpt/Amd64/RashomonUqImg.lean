/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.Spectral.RashomonUq` (`24` fns, `1` export)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenRashomonUqImg := LeanQbe.T.LinkedCert.code bwenRashomonUqCert
  exports ["bwen_ruq_check_bytes"]

public theorem bwenRashomonUq_abiClean :
    abiClean bwenRashomonUqCert.code = true :=
  bwenRashomonUqImg.shards.abiClean_prog

public theorem bwenRashomonUq_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenRashomonUqImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenRashomonUqImg.hostOf base).prog = true := by
  intro base _
  exact bwenRashomonUqImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq

namespace LeanQbe.T.Examples.NumOpt.Amd64.RashomonUqImg

public abbrev bwenRashomonUqImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.bwenRashomonUqImg

public noncomputable abbrev bwenRashomonUqCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.RashomonUq.bwenRashomonUqCert

end LeanQbe.T.Examples.NumOpt.Amd64.RashomonUqImg
