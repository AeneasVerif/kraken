/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate

/-!
# Compatibility Re-Export (`Cpc.Spec.Validate` → `Cpc.CheckCore.Spec.{Core,Inv,Validate}`)

Canonical `[P-Spec]`-pure workspace `StateLens`, invariants, and 42-function FrameCalc contracts
now live in `Cpc.CheckCore.Spec.{Core,Inv,Validate}` (0 theorems; meta-theorems in
`Cpc.CheckCore.Proofs.SpecMeta`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Spec.Validate

export LeanQbe.T.Examples.Cpc.CheckCore.Spec (
  cpcFactCap cpcMarkCap CpcWorkTag CpcWorkVal CpcWork cpcWorkSchema
  mkExpectedCpcState CpcWorkReady cpcBufs u64AtByteOff
  probHdrAt certHdrAt sortRecAt symRecAt nodeRecAt stepHdrAt
  clearFactsRange zeroU32Prefix RawProbFramed RawStepsWalk RawCertFramed
  RawOneSortOk RawSortTableOk rawSortRec rawSortPack RawPoolLt RawOneSymOk
  RawSymTableOk RawDagFramed rawSortBound rawSymBound rawNodeBound
  rawNodeAddr rawNodeRec rawNodeSpack rawSymRec rawSymPoolSlice
  rawNodeNatLitCode rawLocalPoolBase rawLocalPoolLit rawOpChildAt rawOpChildren
  RawNodeLitOk RawNodeSymOk RawOpCoreOk RawOpIntOk RawOpBvSimpleOk RawOpBvIdxOk
  RawOneNodeOk RawNodePrefixOk RawBoolIdsOk RawProbValid RawCertTablesValid
  rawValidStepOpc decodeRawFacts decodeRawScopes
)

export LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate (
  cpcValidateProbSpec cpcValidateCertCoreSpec cpcValidateCertSpec cpcValidateDagSpec
  cpcCarveWorkSpec cpcValidateStepsSpec specs
)

end LeanQbe.T.Examples.Cpc.Spec.Validate
