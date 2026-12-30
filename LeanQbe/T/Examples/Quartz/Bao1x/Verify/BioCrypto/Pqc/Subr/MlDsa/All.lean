/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.Templates
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.NttKronecker
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.OverlayStubs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.RoundingDz

/-!
# ML-DSA BIO Subroutine Verification Suite — Umbrella Entry Point
(`BioCrypto.Pqc.Subr.MlDsa.All`)

Re-exports the complete verified ML-DSA BIO subroutine family across all 108 ML-DSA binaries
(`<= [propext, Classical.choice, Quot.sound]`, `0` sorry):
1. `Templates`: Canonical byte-level `SubImageAt` & `CodeMatchesTemplate` extraction covering
   all 9 self-DMA overlay/probe binaries, all 12 danger-zone binaries (`w6_dz_1bio_c{0..3}` +
   `w7_dz_{4487,65}_c{0..3}`), all 44 radix-4 NTT butterfly sites, all 2 Kronecker SWAR
   unsigned-Plantard sites, all 24 `Decompose` sites, and all 12 `UseHint` sites.
2. `NttKronecker`: Relocatable `ByteIsConstantTimeAt` (`CtProfile.bao1x`) and exact arithmetic
   equivalence for resident Montgomery reduction, radix-4 CT/GS butterflies (`44` binaries),
   and Kronecker SWAR unsigned-Plantard (`w7_kronecker_swar_uplant_both_ct`).
3. `OverlayStubs`: Constant-time & BIO-IO (`CoreIoExec`) verification for all 9 self-DMA overlay
   and probe binaries (`w6_overlay_c{0..3}`, `w6_ovl_probe`, `w5_ovl3_c{0..2}`, `w5_ovl3_probe`).
4. `RoundingDz` (re-exporting `RoundingDzBase` + `RoundingDzDecomp`): Relocatable CT & FIPS 204
   equivalence for `Decompose` (24 binaries), sparse-hint `UseHint` (12 binaries), 6-lane
   infinity-norm check (`w6_dz_1bio_c{0..3}`), and oblivious fixed-`M` danger-zone Batch-4
   FIFO isolation (`mldsa_dz_oblivious_and_batch4_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-- **Top-level ML-DSA BIO Subroutine Summary (Zero Kraken TCB):**
Pure RV32IM bit-vector equivalence with FIPS 204 ML-DSA arithmetic (`Decompose`, `UseHint`,
recovery & sparse-hint bridge, infinity-norm range check) combined with oblivious fixed-`M`
danger-zone soundness and 4-core Batch-4 hardware FIFO-empty isolation (`BioIsa.BioSharedState`). -/
theorem mldsa_subr_suite_summary :
    (∀ a : BitVec 32, -(mldsaQ : Int) < a.toInt → a.toInt < mldsaQ →
      (((rv32Decomp44 a).1.toNat : Int), (rv32Decomp44 a).2.toInt) =
        decompose a.toInt mldsa44.gamma2 ∧
      (((rv32Decomp6587 a).1.toNat : Int), (rv32Decomp6587 a).2.toInt) =
        decompose a.toInt mldsa65.gamma2) ∧
    (∀ (h : Bool) (a : BitVec 32), -(mldsaQ : Int) < a.toInt → a.toInt < mldsaQ →
      ((rv32UseHint44 h a).toNat : Int) = useHint h a.toInt mldsa44.gamma2 ∧
      ((rv32UseHint6587 h a).toNat : Int) = useHint h a.toInt mldsa65.gamma2) ∧
    (∀ (v : BitVec 32) (bound : Nat), 0 < bound → bound < 2 ^ 30 →
      -(2 ^ 30 : Int) ≤ v.toInt → v.toInt < 2 ^ 30 →
      ((v + BitVec.ofNat 32 (bound - 1)).ult (BitVec.ofNat 32 (2 * bound - 1)) = true ↔
        -(bound : Int) < v.toInt ∧ v.toInt < (bound : Int))) ∧
    (∀ (sh : BioSharedState) (cid : CoreId),
      sh.fifoEvents = batch4FifoEmptyCfg → (sh.fifos.get cid).entries.length < 16 →
      ((batch4FifoEmptyMask32 cid &&& sh.aggregatedEvents) ≠ 0#32 ↔
        (sh.fifos.get cid).entries = [])) :=
  ⟨fun a hlo hhi => ⟨rv32Decomp44_eq_math a hlo hhi, rv32Decomp6587_eq_math a hlo hhi⟩,
   fun h a hlo hhi => ⟨rv32UseHint44_eq_math h a hlo hhi, rv32UseHint6587_eq_math h a hlo hhi⟩,
   fun v b hb1 hb2 hv1 hv2 => rv32_rangeCheck_iff v b hb1 hb2 hv1 hv2,
   mldsa_dz_oblivious_and_batch4_sound.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
