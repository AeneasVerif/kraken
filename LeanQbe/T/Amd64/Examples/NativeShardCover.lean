/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert

/-!
# Closed x86-64 Realization of Native `ShardCover` (`LeanQbe.T.Amd64.Examples.NativeShardCover`)

Zero `hbuild` hypotheses, `0` Arm64 imports, strictly `<= std3`:
- `shardCoverCert`: verified SysV x86-64 compiler certificate for all `5` functions of
  `shardCoverUnit.mod` (`shard_lift_lit`, `shard_check_gates`, `shard_check_outs`,
  `check_trim_witness`, `check_mask_cover`).
- `shardCoverImg`: kernel-validated `Nat`-literal image exporting `["check_trim_witness",
  "check_mask_cover"]`.
- `shardCoverReal` (`shardCoverRealX64`): closed host-free `@[native_realization]` serving
  `trimWitnessProc` and `maskCoverProc` directly via `LeanQbe.Attest.runExec` / `runExecBatch`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeShardCover

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

qbe_realize shardCoverUnit
  exports ["check_trim_witness", "check_mask_cover"]
  (name := shardCover) (chunkSize := 5)

/-- Alias for `shardCoverReal` matching the `*RealX64` naming convention. -/
public noncomputable abbrev shardCoverRealX64 :
    Realization byteSem shardCoverUnit :=
  shardCoverReal

/-- Closed host-free x86-64 `CodeImage.Spec` for `check_trim_witness`. -/
public theorem trimWitness_x64_spec :
    shardCoverImg.Spec byteSem trimWitnessDom "check_trim_witness"
      trimWitnessAbi trimWitnessPost :=
  shardCoverReal.lift (by decide) trimWitness_callSpec

/-- Closed host-free x86-64 `CodeImage.Spec` for `check_mask_cover`. -/
public theorem maskCover_x64_spec (covCap : Nat := LeanQbe.T.Examples.Cec.Ref.cecMaxOut) :
    shardCoverImg.Spec byteSem (maskCoverDom covCap) "check_mask_cover"
      (maskCoverAbi covCap) maskCoverPost :=
  shardCoverReal.lift (by decide) (maskCover_callSpec covCap)

/-- Totality on x86-64 for `check_trim_witness`: every admitted triple `#[orig, sub, wit]`
has a `byteSem` run satisfying `trimWitnessPost`. -/
public theorem trimWitness_x64_exists_returns {ins : NativeInputs}
    (hdom : trimWitnessDom ins = true) :
    ∃ obs, shardCoverImg.Returns byteSem "check_trim_witness" trimWitnessAbi ins obs ∧
      trimWitnessProc.Returns ins obs ∧ trimWitnessPost ins obs :=
  shardCoverReal.exists_returns (P := trimWitnessProc) (by decide) hdom

/-- Totality on x86-64 for `check_mask_cover`: every admitted cover buffer has a `byteSem`
run satisfying `maskCoverPost`. -/
public theorem maskCover_x64_exists_returns {covCap : Nat} {ins : NativeInputs}
    (hdom : maskCoverDom covCap ins = true) :
    ∃ obs, shardCoverImg.Returns byteSem "check_mask_cover" (maskCoverAbi covCap) ins obs ∧
      (maskCoverProc covCap).Returns ins obs ∧ maskCoverPost ins obs :=
  shardCoverReal.exists_returns (P := maskCoverProc covCap)
    (show "check_mask_cover" ∈ shardCoverReal.exports by decide) hdom

#assert_std3 shardCoverReal
#assert_std3 trimWitness_x64_spec
#assert_std3 maskCover_x64_spec
#assert_std3 trimWitness_x64_exists_returns
#assert_std3 maskCover_x64_exists_returns

end LeanQbe.T.Amd64.Examples.NativeShardCover
