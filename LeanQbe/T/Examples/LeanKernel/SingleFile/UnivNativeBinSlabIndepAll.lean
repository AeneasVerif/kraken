/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepArisca
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Multi-Binary Universal Zero-Slack 8B-Aligned `NativeBinAlignedSlabIndep` Capstone
(`SingleFile/UnivNativeBinSlabIndepAll`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`) aggregation across the verified static `3`-`ByteArray` native
binaries in `multi6VerifiedBins`:
- `multi5VerifiedBins` + **`multi5_universal_alignedSlabIndep`**: **unconditional** universal
  `NativeBinAlignedSlabIndep` (`0` residual hypotheses!) for `5 / 6` binaries:
  1. `bvSolveVerifiedBin` (`bv_solve_bytes_buf`, `483` fns)
  2. `cecVerifiedBin` (`cec_check_bytes`, `520` fns)
  3. `ariscaVerifiedBin` (`arisca_check_bytes`, `45` fns)
  4. `lratVerifiedBin` (`lrat_check_bytes`, `8` fns)
  5. `orderVerifiedBin` (`order_check_unsat_bytes`, `4` fns)
- **`multi6_universal_alignedSlabIndep_of_fdPairHyp`**: full `multi6VerifiedBins` elimination
  matching `Multi6AlignedSlabIndepHyp` identically, modulo solely Binary #3's exact
  `CecFdPairTailRelocHyp` (`cec_check_aiger_pair` leaves `200` B `FdCtx` unzeroed at
  `[aligned_end - 200, aligned_end)` inside `cec_check_bytes`'s workspace).
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepAll leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepArisca
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple

/-- The `5` verified static native binaries with `100%` unconditional universal
`NativeBinAlignedSlabIndep` (`bvSolve`, `cec`, `arisca`, `lrat`, `order`). -/
@[expose] public def multi5VerifiedBins : List VerifiedNativeBin :=
  [ bvSolveVerifiedBin
  , cecVerifiedBin
  , ariscaVerifiedBin
  , lratVerifiedBin
  , orderVerifiedBin ]

/-- **Unconditional `5 / 6` Universal `NativeBinAlignedSlabIndep`:** eliminates
placement-polymorphic slab-independence hypotheses completely (zero assumptions!) for
`bvSolveVerifiedBin`, `cecVerifiedBin`, `ariscaVerifiedBin`, `lratVerifiedBin`, and
`orderVerifiedBin`. -/
public theorem multi5_universal_alignedSlabIndep :
    ∀ bin ∈ multi5VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc := by
  intro bin hmem b0 b1 workCap hwp
  simp only [multi5VerifiedBins, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact bvSolve_universal_alignedSlabIndep b0 b1 workCap hwp
  · exact cec_universal_alignedSlabIndep b0 b1 workCap hwp
  · exact arisca_universal_alignedSlabIndep b0 b1 workCap hwp
  · exact lrat_universal_alignedSlabIndep b0 b1 workCap hwp
  · exact order_universal_alignedSlabIndep b0 b1 workCap hwp

/-- **Full `6 / 6` `multi6VerifiedBins` Universal `NativeBinAlignedSlabIndep`** (matching
`Multi6AlignedSlabIndepHyp` verbatim), discharging `5 / 6` binaries unconditionally and reducing
`cecFdVerifiedBin` strictly to `CecFdPairTailRelocHyp`. -/
public theorem multi6_universal_alignedSlabIndep_of_fdPairHyp
    (hfd : CecFdPairTailRelocHyp) :
    ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc := by
  intro bin hmem b0 b1 workCap hwp
  simp only [multi6VerifiedBins, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvSolve_universal_alignedSlabIndep b0 b1 workCap hwp
  · exact cec_universal_alignedSlabIndep b0 b1 workCap hwp
  · exact cecFd_universal_alignedSlabIndep_of_pairHyp hfd b0 b1 workCap hwp
  · exact arisca_universal_alignedSlabIndep b0 b1 workCap hwp
  · exact lrat_universal_alignedSlabIndep b0 b1 workCap hwp
  · exact order_universal_alignedSlabIndep b0 b1 workCap hwp

private theorem univNativeBinSlabIndepAll_std3_bundle : True := by
  let _ := @multi5_universal_alignedSlabIndep
  let _ := @multi6_universal_alignedSlabIndep_of_fdPairHyp
  trivial

#assert_std3 univNativeBinSlabIndepAll_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
