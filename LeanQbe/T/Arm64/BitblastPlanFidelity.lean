/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Arm64.KissatAbi
import LeanQbe.T.FlatLemmas

/-!
# AAPCS64 Arm64 End-to-End Fidelity for Modular `Kissat + Bitblast` (`KLinked.kbCert`)

Derives host-generic `Defined` + `FnSpec`, concrete Kraken AArch64 `Eventually` UNSAT soundness,
and closed concrete-host `nvSlabBytes` non-vacuity directly from the zero-recompilation modular
certificate `Bitblast.Build.Arm64.KLinked.kbCert`, together with kernel-proven `kb_emit_eq`
bridging `KEmitData.{fns, hints}` to `kbCert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.BitblastPlanFidelity

open Std.Internal.Sat Std.Tactic.BVDecide
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.Build.Arm64

private theorem hEntry : kissatUnsatPkg.entryFn = "kissat_solve_bytes" := rfl
private theorem hExt : kissatUnsatPkg.mod.externs = [] := rfl
private theorem hEx : kissatUnsatPkg.mod.exits = [] := rfl

private theorem hDisjBool :
    (kissatUnsatPkg.mod.fns.map Fn.name).all
      (fun s => !(bitblastModule.fns.map Fn.name).contains s) = true := by
  t_kernel_rfl

private theorem hDisj :
    ∀ s ∈ kissatUnsatPkg.mod.fns.map Fn.name, s ∉ bitblastModule.fns.map Fn.name := by
  intro s hs hbb
  have h1 := List.all_eq_true.mp hDisjBool s hs
  rw [List.contains_iff_mem.mpr hbb] at h1
  cases h1

/-- Static signature legality for `KLinked.kbMod` (`482` fns) under `armLegalTarget`. -/
theorem kb_arm64_legalSigAll : LegalSigAll armLegalTarget KLinked.kbMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee for `"bv_solve_bytes"` in `KLinked.kbCert`. -/
theorem kb_arm64_bound_le : KLinked.kbCert.bound "bv_solve_bytes" ≤ 2048 :=
  KLinked.kb_bound_le

/-- Kernel-proven emission equality tying `KEmitData.{fns, hints}` to `KLinked.kbCert`. -/
theorem kb_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        KEmitData.fns KEmitData.hints =
      Except.ok (KLinked.kbCert.code, KLinked.kbCert.bounds) :=
  KLinked.kb_emit_eq

/-- Arbitrary-host `Defined` + `FnSpec` for `"bv_solve_bytes"` from `KLinked.kbCert`. -/
theorem kb_arm64_fnSpec
    [hh : Host] (k₀ : Nat) (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    armTarget.Defined hh "bv_solve_bytes" ∧
      armTarget.FnSpec hh "bv_solve_bytes" bvSolveBytesSpec
        (KLinked.kbCert.bound "bv_solve_bytes") 0 :=
  bv_solve_bytes_fnSpec_of_plan_cert arm64KissatAbi kissatUnsatPkg fullPlan
    hEntry hExt hEx hDisj KLinked.kbCert kb_arm64_legalSigAll hh k₀ hc hu

/-- Arbitrary-host AAPCS64 Arm64 end-to-end UNSAT soundness + framing for `KLinked.kbCert`. -/
theorem kb_arm64_unsat_of_host
    [hh : Host] (k₀ : Nat) (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = progPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = progLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = workPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = workCap)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
        (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ m',
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
            ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R))
      ⟨s, Kraken.Labels.label! "bv_solve_bytes"⟩ := by
  refine eventually_weaken _ _ _ _
    (fun _ ⟨hpc, ⟨hcal, hsp'⟩, hrest⟩ => ⟨hpc, hcal, hsp', hrest⟩)
    (bv_solve_bytes_unsat_of_plan_cert arm64KissatAbi kissatUnsatPkg fullPlan
      hEntry hExt hEx hDisj KLinked.kbCert kb_arm64_legalSigAll hh k₀ hc hu
      progPtr progLen workPtr workCap fuel progBytes m Rm R s ra hplen hm
      ⟨hx0, hx1, hx2, hx3, hx4⟩ ⟨hra, hsp⟩ hmem)

/-- Closed concrete-host AAPCS64 Arm64 UNSAT non-vacuity witness on `kbCert.host`. -/
theorem kb_arm64_nv_unsat_run :
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvSlabPtr, nvProgLen, nvSlabWorkPtr, nvWorkCap, nvFuel, ())
    Eventually (armTarget.mach.step KLinked.kbCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (armTarget.mach.mkState
        (armInit.initState (KLinked.kbCert.bound "bv_solve_bytes") nvSlabBytes args)
        (armTarget.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  bv_solve_bytes_nv_run_of_plan_cert arm64KissatAbi kissatUnsatPkg fullPlan
    hEntry hExt hEx hDisj KLinked.kbCert kb_arm64_legalSigAll arm64KissatAbi.maxStack_ge

end LeanQbe.T.Arm64.BitblastPlanFidelity
