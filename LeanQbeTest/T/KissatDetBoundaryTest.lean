/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.DetReloc.Target

/-!
# Kissat PR-3a Boundary & Target-Parametric Determinism Smoke Suite (`KissatDetBoundaryTest`)

Smoke-checks all Theorem B PR-3a deliverables cleanly (`<= 100` cols, `0` `Amd64`/`Arm64` imports):
1. `kissat_solve_bytes_reloc`: pairwise placement invariance + `wlen < 3456` early-return `0#64`.
2. `kissat_solve_bytes_reloc_indep_of_ext0`: Bitblast `[0, 2304)` overlay independence.
3. `kissat_solve_bytes_pure_det`: pure buffer-address-free observable via `detFunc_of_reloc`.
4. Arch-parametric machine-level `Target.lean` theorems (`kissat_solve_bytes_det_of_cert`,
   `kissat_solve_bytes_ext0_det_of_cert`, `kissat_solve_bytes_zero_work_det_of_cert`).
5. `#guard_msgs in #print axioms` confirming `<= std3` (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatDetBoundaryTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.DetReloc

/-- Concrete disjoint valid placement helper check (`DetBuffersOk` + `DisjointBytes`). -/
theorem check_reloc_smoke
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf₁ : DetBuffersOk inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersOk inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw_len : wInit₁.length = wInit₂.length)
    (hscal : kissatScalarBytesEq wInit₁ wInit₂) :
    (detOutcome kissatModule fnSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₁.length, fuel, ())
      ((cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁))).1 =
    (detOutcome kissatModule fnSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
        BitVec.ofNat 64 wInit₂.length, fuel, ())
      ((cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂))).1 :=
  (kissat_solve_bytes_reloc hbuf₁ hdj₁ hbuf₂ hdj₂ hw_len hscal).1

/-- Smoke check for Bitblast `[0, 2304)` overlay independence
(`kissat_solve_bytes_reloc_indep_of_ext0`). -/
theorem check_ext0_overlay_smoke
    {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf₁ : DetBuffersOk inPtr₁ workPtr₁ cnfBytes.length wInit₁.length)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wInit₁.length)
    (hbuf₂ : DetBuffersOk inPtr₂ workPtr₂ cnfBytes.length wInit₂.length)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wInit₂.length)
    (hw3456 : 3456 ≤ wInit₁.length) (hw_len : wInit₁.length = wInit₂.length)
    (htail : ∀ off, 2304 ≤ off → off < wInit₁.length → wInit₁[off]? = wInit₂[off]?) :
    (detOutcome kissatModule fnSolveBytes
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁,
        BitVec.ofNat 64 wInit₁.length, fuel, ())
      ((cnfBytes.At inPtr₁).union (wInit₁.At workPtr₁))).1 =
    (detOutcome kissatModule fnSolveBytes
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂,
        BitVec.ofNat 64 wInit₂.length, fuel, ())
      ((cnfBytes.At inPtr₂).union (wInit₂.At workPtr₂))).1 :=
  (kissat_solve_bytes_ext0_det_of_cert hbuf₁ hdj₁ hbuf₂ hdj₂ hw3456 hw_len htail).1

/-- Arch-parametric smoke check exercising `kissat_solve_bytes_zero_work_det_of_cert` over an
arbitrary `{T : Target} [PostPairOk T]` and `LinkedCert`. -/
theorem check_target_zero_work_smoke
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl (kissatModule.inlinePlan fullPlan) [] [] nX maxBound)
    (hleg : LegalSigAll lt kissatModule.fns) :
    ∃ solveDet : { x : List UInt8 × Nat × BitVec 64 // x.1.length + x.2.1 < 2 ^ 56 } →
        BitVec 64 × List UInt8 × List UInt8,
      ∀ (h : T.mach.Host) (k₀ : Nat),
        cert.code.IsInfixAt (T.mach.prog h) k₀ → T.LabelsUnique h →
        ∀ (cnfBytes : List UInt8) (wlen : Nat) (fuel inPtr workPtr : BitVec 64)
          (hfit : cnfBytes.length + wlen < 2 ^ 56),
          DetBuffersOk inPtr workPtr cnfBytes.length wlen →
          DisjointBytes inPtr cnfBytes.length workPtr wlen →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn (as := [i64, i64, i64, i64, i64])
              (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr,
                BitVec.ofNat 64 wlen, fuel, ()) s →
            T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆
              Eq ((cnfBytes.At inPtr).union ((List.replicate wlen 0).At workPtr)) ⋆
              T.Entry (T.mach.getGpr s T.frame.sp) ra
                (cert.bound "kissat_solve_bytes") ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                let obs := solveDet ⟨(cnfBytes, wlen, fuel), hfit⟩
                T.mach.pc st = ra ∧
                Solver.SolveBytesPostDual cnfBytes inPtr workPtr fuel wlen obs.1 ∧
                T.RetsIn (bs := [i64]) (obs.1, ()) (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                ∃ wOut : List UInt8, wOut.length = wlen ∧
                  maskKissatScalars wOut = obs.2.1 ∧
                  (obs.1 = 10#64 → extractSolverModel workPtr wOut = obs.2.2) ∧
                  (T.mach.mem (T.mach.data st) =⋆
                    bytes inPtr cnfBytes ⋆ bytes workPtr wOut ⋆
                    T.Exit (T.mach.getGpr s T.frame.sp)
                      (cert.bound "kissat_solve_bytes") ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h "kissat_solve_bytes")) :=
  kissat_solve_bytes_zero_work_det_of_cert cert hleg

/-! ## Axiom Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Kissat.DetReloc.kissat_solve_bytes_reloc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kissat_solve_bytes_reloc

/--
info: 'LeanQbe.T.Examples.Kissat.DetReloc.kissat_solve_bytes_reloc_indep_of_ext0'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kissat_solve_bytes_reloc_indep_of_ext0

/--
info: 'LeanQbe.T.Examples.Kissat.DetReloc.kissat_solve_bytes_pure_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kissat_solve_bytes_pure_det

/--
info: 'LeanQbe.T.Examples.Kissat.DetReloc.kissat_solve_bytes_det_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kissat_solve_bytes_det_of_cert

/--
info: 'LeanQbe.T.Examples.Kissat.DetReloc.kissat_solve_bytes_ext0_det_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kissat_solve_bytes_ext0_det_of_cert

/--
info: 'LeanQbe.T.Examples.Kissat.DetReloc.kissat_solve_bytes_zero_work_det_of_cert'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kissat_solve_bytes_zero_work_det_of_cert

end LeanQbeTest.T.KissatDetBoundaryTest
