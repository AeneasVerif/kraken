/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Amd64.KissatAbi
import LeanQbe.T.FlatLemmas

/-!
# SysV x64 End-to-End Fidelity for Modular `Kissat + Bitblast` (`KLinked.kbCert`)

Derives host-generic `Defined` + `FnSpec`, concrete Kraken x64 `Eventually` UNSAT soundness, and
closed concrete-host `nvSlabBytes` non-vacuity directly from the zero-recompilation modular
certificate `Bitblast.Build.Amd64.KLinked.kbCert`, together with kernel-proven `kb_emit_eq`
bridging `KEmitData.{fns, hints}` to `kbCert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.BitblastPlanFidelity

open Std.Internal.Sat Std.Tactic.BVDecide
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64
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
open LeanQbe.T.Examples.Bitblast.Build.Amd64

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

/-- Static signature legality for `KLinked.kbMod` (`482` fns) under `x64LegalTarget`. -/
theorem kb_x64_legalSigAll : LegalSigAll x64LegalTarget KLinked.kbMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee for `"bv_solve_bytes"` in `KLinked.kbCert`. -/
theorem kb_x64_bound_le : KLinked.kbCert.bound "bv_solve_bytes" ≤ 2048 :=
  KLinked.kb_bound_le

/-- Kernel-proven emission equality tying `KEmitData.{fns, hints}` to `KLinked.kbCert`. -/
theorem kb_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        KEmitData.fns KEmitData.hints =
      Except.ok (KLinked.kbCert.code, KLinked.kbCert.bounds) :=
  KLinked.kb_emit_eq

/-- Arbitrary-host `Defined` + `FnSpec` for `"bv_solve_bytes"` from `KLinked.kbCert`. -/
theorem kb_x64_fnSpec
    [hh : Host] (k₀ : Nat) (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "bv_solve_bytes" ∧
      x64Target.FnSpec hh "bv_solve_bytes" bvSolveBytesSpec
        (KLinked.kbCert.bound "bv_solve_bytes") 0 :=
  bv_solve_bytes_fnSpec_of_plan_cert x64KissatAbi kissatUnsatPkg fullPlan
    hEntry hExt hEx hDisj KLinked.kbCert kb_x64_legalSigAll hh k₀ hc hu

/-- Arbitrary-host SysV x64 end-to-end UNSAT soundness + framing for `KLinked.kbCert`. -/
theorem kb_x64_unsat_of_host
    [hh : Host] (k₀ : Nat) (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = progPtr)
    (hrsi : s.regs.get64 .rsi = progLen)
    (hrdx : s.regs.get64 .rdx = workPtr)
    (hrcx : s.regs.get64 .rcx = workCap)
    (hr8 : s.regs.get64 .r8 = fuel)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
          (KLinked.kbCert.bound "bv_solve_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ m',
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            st.data.regs.get64 .rax = 20#64) ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes" + 8) ⋆ R))
      ⟨s, Kraken.Labels.label! "bv_solve_bytes"⟩ := by
  refine eventually_weaken _ _ _ _
    (fun _ ⟨hpc, ⟨hcal, hrsp⟩, hrest⟩ => ⟨hpc, hcal, hrsp, hrest⟩)
    (bv_solve_bytes_unsat_of_plan_cert x64KissatAbi kissatUnsatPkg fullPlan
      hEntry hExt hEx hDisj KLinked.kbCert kb_x64_legalSigAll hh k₀ hc hu
      progPtr progLen workPtr workCap fuel progBytes m Rm R s ra hplen hm
      ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩ hsp hmem)

/-- Closed concrete-host SysV x64 UNSAT non-vacuity witness on `kbCert.host`. -/
theorem kb_x64_nv_unsat_run :
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvSlabPtr, nvProgLen, nvSlabWorkPtr, nvWorkCap, nvFuel, ())
    Eventually (x64Target.mach.step KLinked.kbCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (x64Target.mach.mkState
        (x64Init.initState (KLinked.kbCert.bound "bv_solve_bytes") nvSlabBytes args)
        (x64Target.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  bv_solve_bytes_nv_run_of_plan_cert x64KissatAbi kissatUnsatPkg fullPlan
    hEntry hExt hEx hDisj KLinked.kbCert kb_x64_legalSigAll x64KissatAbi.maxStack_ge

end LeanQbe.T.Amd64.BitblastPlanFidelity
