/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertProof
import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.KissatAbi
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Proofs.Full
public import LeanQbe.T.Examples.Bitblast.Build.Flat
public import LeanQbe.T.Logic.Mem
public import LeanQbeTest.T.BitblastCertCommon
public import LeanQbeTest.T.BitblastCertX64S0
public import LeanQbeTest.T.BitblastCertX64S1
public import LeanQbeTest.T.BitblastCertX64S2
public import LeanQbeTest.T.BitblastCertX64S3
public import LeanQbeTest.T.BitblastCertX64S4
public import LeanQbeTest.T.BitblastCertX64S5
public import Kraken.Mem
public import Kraken.Separation
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Bitblast SysV x86-64 Linked Certificate (`BitblastCertX64`)

Assembles the six sliced `(flat := true)` Bitblast certificates (`bitblastCertX64S0`..`S5`, `64`
fns) into `bitblastTailX64Cert` and closes it with `kissatStubX64Cert` via `LinkedCert.append`
(`65` functions total, `0` externs, `0` exits), proving:
* `bitblastX64_bv_solve_bytes_fnSpec`: machine-level `Defined` + `FnSpec` for `bv_solve_bytes`;
* `bitblastX64_bv_solve_bytes_unsat_sound` / `bitblastX64_host_bv_solve_bytes_unsat_sound`:
  end-to-end machine-code UNSAT soundness (`rax = 20#64 -> ∀ prog, parse = some prog → prog.Unsat`);
* `bitblastX64_nv_unsat_run`: concrete `Mem 64` `Eventually` non-vacuity on `nvProgBytes`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BitblastCertX64

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.Bedrock2.Test
open Kraken (Labels)
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbeTest.T.BitblastCertCommon
open LeanQbeTest.T.BitblastCertX64S0
open LeanQbeTest.T.BitblastCertX64S1
open LeanQbeTest.T.BitblastCertX64S2
open LeanQbeTest.T.BitblastCertX64S3
open LeanQbeTest.T.BitblastCertX64S4
open LeanQbeTest.T.BitblastCertX64S5

@[expose] noncomputable def bitblastPref1X64Cert :=
  bitblastCertX64S0.append bitblastCertX64S1 (mod := bitblastPref1Mod)
    (by exact List.take_add (l := bitblastFlatMod.fns) (i := 11) (j := 11)) (by t_kernel_rfl)

@[expose] noncomputable def bitblastPref2X64Cert :=
  bitblastPref1X64Cert.append bitblastCertX64S2 (mod := bitblastPref2Mod)
    (by exact List.take_add (l := bitblastFlatMod.fns) (i := 22) (j := 11)) (by t_kernel_rfl)

@[expose] noncomputable def bitblastPref3X64Cert :=
  bitblastPref2X64Cert.append bitblastCertX64S3 (mod := bitblastPref3Mod)
    (by exact List.take_add (l := bitblastFlatMod.fns) (i := 33) (j := 11)) (by t_kernel_rfl)

@[expose] noncomputable def bitblastPref4X64Cert :=
  bitblastPref3X64Cert.append bitblastCertX64S4 (mod := bitblastPref4Mod)
    (by exact List.take_add (l := bitblastFlatMod.fns) (i := 44) (j := 10)) (by t_kernel_rfl)

@[expose] noncomputable def bitblastTailX64Cert :=
  bitblastPref4X64Cert.append bitblastCertX64S5 (mod := bitblastFlatMod)
    (by exact (List.take_append_drop 54 bitblastFlatMod.fns).symm) (by t_kernel_rfl)

@[expose] noncomputable def bitblastX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      bitblastLinkedMod [] [] 0 2048 :=
  kissatStubX64Cert.append bitblastTailX64Cert
    bitblastLinkedMod_fns_flat_eq (by t_kernel_rfl)

private theorem bitblastLinkedMod_x64_legal_check :
    checkLegalSigAll x64LegalTarget bitblastLinkedMod.fns = true := by
  t_kernel_rfl

theorem bitblastX64_legalSigAll : LegalSigAll x64LegalTarget bitblastLinkedMod.fns :=
  legalSigAll_of_check bitblastLinkedMod_x64_legal_check

theorem bitblastX64_bv_solve_bytes_fnSpec [hh : x64Target.mach.Host]
    (k₀ : Nat) (hc : bitblastX64Cert.code.IsInfixAt hh.prog k₀)
    (hu : x64Target.LabelsUnique hh) :
    x64Target.Defined hh "bv_solve_bytes" ∧
    x64Target.FnSpec hh "bv_solve_bytes"
      (bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (bitblastX64Cert.bound "bv_solve_bytes") 0 :=
  bitblast_bv_solve_bytes_fnSpec_of bitblastX64Cert bitblastX64_legalSigAll hh k₀ hc hu

theorem bitblastX64_host_bv_solve_bytes_fnSpec :
    x64Target.Defined bitblastX64Cert.host "bv_solve_bytes" ∧
    x64Target.FnSpec bitblastX64Cert.host "bv_solve_bytes"
      (bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (bitblastX64Cert.bound "bv_solve_bytes") 0 :=
  bitblast_host_bv_solve_bytes_fnSpec_of bitblastX64Cert bitblastX64_legalSigAll

theorem bitblastX64_bv_solve_bytes_unsat_sound [hh : x64Target.mach.Host]
    (k₀ : Nat) (hc : bitblastX64Cert.code.IsInfixAt hh.prog k₀)
    (hu : x64Target.LabelsUnique hh)
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hargs : x64Target.ArgsIn (as := [i64, i64, i64, i64, i64])
      (progPtr, progLen, workPtr, workCap, fuel, ()) s)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (bitblastX64Cert.bound "bv_solve_bytes"))
          (bitblastX64Cert.bound "bv_solve_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 hh.exe)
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
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (bitblastX64Cert.bound "bv_solve_bytes"))
              (bitblastX64Cert.bound "bv_solve_bytes" + 8) ⋆ R))
      ⟨s, Labels.label! "bv_solve_bytes"⟩ :=
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, ⟨hcs, hsp'⟩, hrest⟩ => ⟨hpc, hcs, hsp', hrest⟩)
    (bitblast_unsat_of_abi x64KissatAbi hh (bitblastX64_bv_solve_bytes_fnSpec k₀ hc hu).2
      progPtr progLen workPtr workCap fuel progBytes m Rm R s ra hplen hm hargs hsp hmem)

theorem bitblastX64_host_bv_solve_bytes_unsat_sound
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hargs : x64Target.ArgsIn (as := [i64, i64, i64, i64, i64])
      (progPtr, progLen, workPtr, workCap, fuel, ()) s)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (bitblastX64Cert.bound "bv_solve_bytes"))
          (bitblastX64Cert.bound "bv_solve_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (x64Target.mach.step bitblastX64Cert.host)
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
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (bitblastX64Cert.bound "bv_solve_bytes"))
              (bitblastX64Cert.bound "bv_solve_bytes" + 8) ⋆ R))
      (x64Target.mach.mkState s
        (x64Target.mach.labelAddr bitblastX64Cert.host "bv_solve_bytes")) :=
  bitblastX64_bv_solve_bytes_unsat_sound (hh := bitblastX64Cert.host) 0
    bitblastX64Cert.code_infix_host bitblastX64Cert.labelsUnique
    progPtr progLen workPtr workCap fuel progBytes m Rm R s ra hplen hm hargs hsp hmem

theorem bitblastX64_nv_unsat_run :
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvSlabPtr, nvProgLen, nvSlabWorkPtr, nvWorkCap, nvFuel, ())
    Eventually (x64Target.mach.step bitblastX64Cert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (x64Target.mach.mkState
        (x64Init.initState (bitblastX64Cert.bound "bv_solve_bytes") nvSlabBytes args)
        (x64Target.mach.labelAddr bitblastX64Cert.host "bv_solve_bytes")) :=
  bitblast_nv_unsat_run_of bitblastX64Cert x64Init bitblastX64_host_bv_solve_bytes_fnSpec.2
    (by decide) (by decide)

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``bitblastLinkedMod_x64_legal_check, ``bitblastX64_legalSigAll,
  ``bitblastX64_bv_solve_bytes_fnSpec, ``bitblastX64_host_bv_solve_bytes_fnSpec,
  ``bitblastX64_bv_solve_bytes_unsat_sound, ``bitblastX64_host_bv_solve_bytes_unsat_sound,
  ``bitblastX64_nv_unsat_run]

end LeanQbeTest.T.BitblastCertX64
