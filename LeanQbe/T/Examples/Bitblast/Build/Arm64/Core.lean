/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Flat
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S0
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S1
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S2
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S3
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S4
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core.S5
import LeanQbe.T.FlatLemmas

/-!
# Shared Bitblast Core Certificate (`Bitblast.Build.Arm64.Core`)

Links the 6 parallel Bitblast core shards (`Core.S0`..`Core.S5`, `63` fns) into `coreLC` for
`Split.bbCoreModule` on AAPCS64 Arm64.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.Core

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Bitblast.Build
open LeanQbe.T.Examples.Bitblast.Src.Full LeanQbe.T.Examples.Bitblast.Src.Split
open scoped LeanQbe.T

/-- Ordered list of all `6` Bitblast core segment chunks. -/
@[expose] noncomputable def allSegs :
    List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [S0.cert, S1.cert, S2.cert, S3.cert, S4.cert, S5.cert]

theorem core_fns_eq : bbCoreModule.fns = SegChunks.allFns allSegs := by
  change bbCoreFns = SegChunks.allFns [S0.cert, S1.cert, S2.cert, S3.cert, S4.cert, S5.cert]
  rw [bbCoreFns_eq_take, ← bitblastModule_fns, ← bitblastFlatMod_fns_eq]
  t_kernel_rfl

theorem core_link : checkLinkList armLayout [] (SegChunks.allChunks allSegs) = true := by
  t_kernel_rfl

/-- Whole-core `LinkedCert` for `bbCoreModule` (`63` fns, `ext₀ = []`, `maxBound = 2048`). -/
@[expose] noncomputable def coreLC :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean bbCoreModule [] [] 0 2048 :=
  LinkedCert.ofSegs allSegs core_fns_eq core_link

end LeanQbe.T.Examples.Bitblast.Build.Arm64.Core
