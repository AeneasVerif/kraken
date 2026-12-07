/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.KissatFiDet
import LeanQbe.T.Examples.FastInterp.BvFiDet

/-!
# PR-SD6 Theorem B Agreement Bridge Test Suite (`FastInterpDetBridgeTest`)

Type-level instantiation checks and single-line `#print axioms` (`<= std3`, `0` unsafe, `0` ISA
imports) covering EVERY exported theorem of:
- `LeanQbe.T.Examples.FastInterp.KissatFiDet` (14 exports)
- `LeanQbe.T.Examples.FastInterp.BvFiDetOverlay` (12 exports)
- `LeanQbe.T.Examples.FastInterp.BvFiDetReloc` (2 exports)
- `LeanQbe.T.Examples.FastInterp.BvFiDet` (7 exports)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpDetBridgeTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.DetReloc

/-! ## 1. Type-Level Instantiation Checks: Kissat Theorem B Bridge -/

example {len1 len2 n : Nat} (h16 : 16 ≤ len1) (hpad : fiInnerWorkPad len1 len2 ≤ n)
    (h56 : len1 + len2 + n < 2 ^ 56) :
    DetBuffersOk fiInnerInPtr (fiInnerWorkPtr len1 len2) (len1 - 16)
      (fiInnerWorkCap len1 len2 n) ∧
    DisjointBytes fiInnerInPtr (len1 - 16) (fiInnerWorkPtr len1 len2)
      (fiInnerWorkCap len1 len2 n) :=
  ⟨kissatFi_inner_detBuffersOk h16 hpad h56, kissatFi_inner_disjointBytes h16 h56⟩

example :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 //
        x.1.length + x.2.1.length < 2 ^ 56 } → BitVec 64 × List UInt8 × List UInt8,
      ∀ {prog : Prog} (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
        (bs1 bs2 : ByteArray) (n : Nat)
        (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
        (h56 : bs1.size + bs2.size + n < 2 ^ 56) (hFit : bs1.size + bs2.size + n < USize.size),
        let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
        let cnf := FiHdr.payload bs1.data.toList
        let cap := fiInnerWorkCap bs1.size bs2.size n
        let fuel := readU64LE bs1.data.toList 0
        let obs := F ⟨(cnf, maskKissatScalars (List.replicate cap 0), fuel), by
          have hcl : cnf.length = bs1.size - 16 := by
            simp [cnf, FiHdr.payload, fiHdrSize, Array.length_toList]
          have hcap_le : cap ≤ n := Nat.sub_le _ _
          rw [maskKissatScalars_length, List.length_replicate, hcl]; omega⟩
        let fiRes := runFastInterp V bs1 bs2 n trivial hFit
        let fiObs := kissatFiObs bs1.size bs2.size fiRes.1 fiRes.2
        fiObs.rc.toBitVec = obs.1 ∧ fiObs.model.data.toList = obs.2.2 := by
  obtain ⟨F, _, hrun⟩ := kissatFi_run_eq_pureDet
  refine ⟨F, fun {prog} hc bs1 bs2 n h16 hpad h56 hFit => ?_⟩
  obtain ⟨rc, mem', _, hres, _, _, _, _, _, _, _, hrc, hmod⟩ :=
    hrun hc bs1 bs2 n h16 hpad h56 hFit
      (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have h1 : (runFastInterp
      (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
      bs1 bs2 n trivial hFit) = (rc, extractOut bs1.size bs2.size n mem') := hres
  dsimp only
  rw [h1]
  exact ⟨hrc, hmod⟩

example {prog : Prog} (hc : FastInterp.compile (kissatFiModOfDual kissatDualPkg) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56) (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let cnf := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let obs := kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    (kissatFiObs bs1.size bs2.size fiRes.1 fiRes.2).rc.toBitVec = obs.1 := by
  obtain ⟨rc, mem', _, hres, _, _, _, _, _, _, _, hrc, _⟩ :=
    kissatFiDual_run_eq_pureDet hc bs1 bs2 n h16 hpad h56 hFit
      (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have h1 : runFastInterp
      (kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
      bs1 bs2 n trivial hFit = (rc, extractOut bs1.size bs2.size n mem') := hres
  dsimp only
  rw [h1]
  exact hrc

example := @kissatFi_runFastInterp_obs_eq_kissatSolveObs
example := @kissatFi_eq_native_zero_work
example := @kissatFiDual_eq_native_zero_work

/-! ## 2. Type-Level Instantiation Checks: Bitblast Theorem B Bridge -/

example : (kbPlanLinkedMod kissatUnsatPkg).opsDet = true :=
  kbPlanLinkedMod_opsDet kissatUnsatPkg rfl

example :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 // x.1.length + x.2.1.length < 2 ^ 56 } →
        BitVec 64 × BitVec 64 × List UInt8,
      ∀ {prog : Prog}
        (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok prog)
        (bs1 bs2 : ByteArray) (n : Nat)
        (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
        (h56 : bs1.size + bs2.size + n < 2 ^ 56) (hFit : bs1.size + bs2.size + n < USize.size),
        let V := bvFi_verified6 hc
        let pbs := FiHdr.payload bs1.data.toList
        let cap := fiInnerWorkCap bs1.size bs2.size n
        let fuel := readU64LE bs1.data.toList 0
        let obs := F ⟨(pbs, List.replicate cap 0, fuel), by
          have hpl : pbs.length = bs1.size - 16 := by
            simp [pbs, FiHdr.payload, fiHdrSize, Array.length_toList]
          have hcap_le : cap ≤ n := Nat.sub_le _ _
          rw [List.length_replicate, hpl]; omega⟩
        let fiRes := runFastInterp V bs1 bs2 n trivial hFit
        let fiObs := bvFiObs bs1.size bs2.size fiRes.1 fiRes.2
        fiObs.rc.toBitVec = obs.1 ∧
        fiObs.magic.toBitVec = obs.2.1 ∧
        fiObs.model.data.toList = obs.2.2 := by
  obtain ⟨F, _, hrun⟩ := bvFi_run_eq_pureDet
  refine ⟨F, fun {prog} hc bs1 bs2 n h16 hpad h56 hFit => ?_⟩
  obtain ⟨rc, mem', _, hres, _, _, _, _, _, hrc, hmag, hmod⟩ :=
    hrun hc bs1 bs2 n h16 hpad h56 hFit
      (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have h1 : runFastInterp (bvFi_verified6 hc) bs1 bs2 n trivial hFit =
      (rc, extractOut bs1.size bs2.size n mem') := hres
  dsimp only
  rw [h1]
  exact ⟨hrc, hmag, hmod⟩

example := @kbPlanLinked_kissatOverlay
example := @bv_solve_bytes_reloc
example := @bv_solve_bytes_pure_det
example := @bvFi_runFastInterpWith_eq_inner
example := @bvFi_runFastInterp_obs_eq_inner
example := @bv_solve_bytes_zero_work_det_of_cert
example := @bvFi_eq_native_zero_work

/-! ## 3. Single-Line Axiom Audit (`<= std3`, All 35 Exported Theorems) -/

#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_inner_detBuffersOk
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_inner_disjointBytes
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_inner_frame_split
#print axioms LeanQbe.T.Examples.FastInterp.fiReadU64LEBA_toBitVec
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiExtractModelBA_toList
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiObs_eq_list
#print axioms LeanQbe.T.Examples.FastInterp.kissat_solve_fi_not_mem_kissat
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_detOutcome_eq_inner
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_runFastInterpWith_eq_kissatSolveObs
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_run_eq_pureDet
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiDual_run_eq_pureDet
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_runFastInterp_obs_eq_kissatSolveObs
#print axioms LeanQbe.T.Examples.FastInterp.kissatFi_eq_native_zero_work
#print axioms LeanQbe.T.Examples.FastInterp.kissatFiDual_eq_native_zero_work

#print axioms LeanQbe.T.Examples.FastInterp.module_inlinePlan_opsDet
#print axioms LeanQbe.T.Examples.FastInterp.bvSolveBytes_opsDet
#print axioms LeanQbe.T.Examples.FastInterp.bitblastModule_opsDet
#print axioms LeanQbe.T.Examples.FastInterp.kbPlanLinkedMod_opsDet
#print axioms LeanQbe.T.Examples.FastInterp.bvSolveBytesFn_eq_driver
#print axioms LeanQbe.T.Examples.FastInterp.driver_bvSolveBytes_mem_kbPlanLinked
#print axioms LeanQbe.T.Examples.FastInterp.kbPlanLinked_namesNodup
#print axioms LeanQbe.T.Examples.FastInterp.kbPlanLinked_bbCore_sub
#print axioms LeanQbe.T.Examples.FastInterp.loadWord64LE_eq_readU64LE
#print axioms LeanQbe.T.Examples.FastInterp.bv_solve_bytes_lt128_eq
#print axioms LeanQbe.T.Examples.FastInterp.kbPlanLinked_kissatOverlay_strong
#print axioms LeanQbe.T.Examples.FastInterp.kbPlanLinked_kissatOverlay

#print axioms LeanQbe.T.Examples.FastInterp.bv_solve_bytes_reloc
#print axioms LeanQbe.T.Examples.FastInterp.bv_solve_bytes_pure_det

#print axioms LeanQbe.T.Examples.FastInterp.bvFiWorkMagicBA_toBitVec
#print axioms LeanQbe.T.Examples.FastInterp.bvFiObs_eq_list
#print axioms LeanQbe.T.Examples.FastInterp.bvFi_runFastInterpWith_eq_inner
#print axioms LeanQbe.T.Examples.FastInterp.bvFi_run_eq_pureDet
#print axioms LeanQbe.T.Examples.FastInterp.bvFi_runFastInterp_obs_eq_inner
#print axioms LeanQbe.T.Examples.FastInterp.bv_solve_bytes_zero_work_det_of_cert
#print axioms LeanQbe.T.Examples.FastInterp.bvFi_eq_native_zero_work

#print axioms LeanQbe.T.Examples.FastInterp.wrap5Fuel_orRun_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.wrap5Fuel_inner_orRun_framed
#print axioms LeanQbe.T.Examples.FastInterp.wrap5Fuel_detOutcome_eq_inner
#print axioms LeanQbe.T.Examples.FastInterp.wrap5Fuel_runFastInterpWith_inner_bytes
#print axioms LeanQbe.T.Examples.FastInterp.det_zero_work_eventually_of_fnSpec
#print axioms LeanQbe.T.Examples.FastInterp.wrap5Fuel_native_eventually_of_fnSpec

end LeanQbeTest.T.FastInterpDetBridgeTest
