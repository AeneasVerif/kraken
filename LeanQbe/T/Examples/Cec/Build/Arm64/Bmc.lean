/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Cec.Build.BmcFlat
public import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc

/-!
# AIGER 1.9 BMC Segment Certificate (`Cec.Build.Arm64.Bmc`)

Certifies all `24` C0 functions of `aigBmcModule` against `Oracle.Arm64.Bmc.ext`
(sole extern `cec_check_bytes`, bound `1904` B) on AAPCS64 Arm64 (`maxBound = 4096`, `0`
`Spill`/`Live` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.Build.Arm64.Bmc

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Cec.Build
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open scoped LeanQbe.T

seg_cert! cert armTarget armLayout armLegalTarget armLabelClean
  LeanQbe.T.Examples.Cec.Build.aigBmcFlatMod.fns
  (hints := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc.hints)
  (ext := LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Bmc.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 4096) (pruneExt := true)

theorem bmc_fns_eq : aigBmcModule.fns = SegChunks.allFns [cert] := by
  change aigBmcModule.fns = cert.fns ++ []
  rw [List.append_nil]
  exact aigBmcFlatMod_fns_eq.symm

theorem bmc_link :
    checkLinkList armLayout Oracle.Arm64.Bmc.ext (SegChunks.allChunks [cert]) = true := by
  t_kernel_rfl

/-- `LinkedCert` for `aigBmcModule` (`24` fns, `1` extern, `maxBound = 4096`). -/
@[expose] noncomputable def aigBmcLC :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      aigBmcModule Oracle.Arm64.Bmc.ext [] 0 4096 :=
  LinkedCert.ofSegs [cert] bmc_fns_eq bmc_link

end LeanQbe.T.Examples.Cec.Build.Arm64.Bmc
