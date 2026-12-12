/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertProof
import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.KissatAbi
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Proofs.Full
public import LeanQbe.T.Examples.Bitblast.Build.Flat
public import LeanQbe.T.Logic.Mem
public import LeanQbeTest.T.BitblastCertCommon
public import LeanQbeTest.T.BitblastCertArm64S0
public import LeanQbeTest.T.BitblastCertArm64S1
public import LeanQbeTest.T.BitblastCertArm64S2
public import LeanQbeTest.T.BitblastCertArm64S3
public import LeanQbeTest.T.BitblastCertArm64S4
public import LeanQbeTest.T.BitblastCertArm64S5
public import Kraken.Mem
public import Kraken.Separation
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Bitblast AAPCS64 Arm64 Linked Certificate (`BitblastCertArm64`)

Assembles the six sliced `(flat := true)` Bitblast certificates (`bitblastCertArm64S0`..`S5`, `64`
fns) into `bitblastTailArm64Cert` and closes it with `kissatStubArm64Cert` via `LinkedCert.append`
(`65` functions total, `0` externs, `0` exits), proving:
* `bitblastArm64_bv_solve_bytes_fnSpec`: machine-level `Defined` + `FnSpec` for `bv_solve_bytes`;
* `bitblastArm64_bv_solve_bytes_unsat_sound` / `bitblastArm64_host_bv_solve_bytes_unsat_sound`:
  end-to-end machine-code UNSAT soundness (`X0 = 20#64 -> ∀ prog, parse = some prog → prog.Unsat`);
* `bitblastArm64_nv_unsat_run`: concrete `Mem 64` `Eventually` non-vacuity on `nvProgBytes`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BitblastCertArm64

open Std Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.Bedrock2.Test
open Kraken (Labels)
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.Build
open LeanQbeTest.T.BitblastCertCommon
open LeanQbeTest.T.BitblastCertArm64S0
open LeanQbeTest.T.BitblastCertArm64S1
open LeanQbeTest.T.BitblastCertArm64S2
open LeanQbeTest.T.BitblastCertArm64S3
open LeanQbeTest.T.BitblastCertArm64S4
open LeanQbeTest.T.BitblastCertArm64S5

@[expose] noncomputable def bitblastPref1Arm64Cert :=
  bitblastCertArm64S0.append bitblastCertArm64S1 (mod := bitblastPref1Mod)
    (by exact List.take_add (l := bitblastFlatMod.fns) (i := 11) (j := 11)) (by t_kernel_rfl)

@[expose] noncomputable def bitblastPref2Arm64Cert :=
  bitblastPref1Arm64Cert.append bitblastCertArm64S2 (mod := bitblastPref2Mod)
    (by exact List.take_add (l := bitblastFlatMod.fns) (i := 22) (j := 11)) (by t_kernel_rfl)

@[expose] noncomputable def bitblastPref3Arm64Cert :=
  bitblastPref2Arm64Cert.append bitblastCertArm64S3 (mod := bitblastPref3Mod)
    (by exact List.take_add (l := bitblastFlatMod.fns) (i := 33) (j := 11)) (by t_kernel_rfl)

@[expose] noncomputable def bitblastPref4Arm64Cert :=
  bitblastPref3Arm64Cert.append bitblastCertArm64S4 (mod := bitblastPref4Mod)
    (by exact List.take_add (l := bitblastFlatMod.fns) (i := 44) (j := 10)) (by t_kernel_rfl)

@[expose] noncomputable def bitblastTailArm64Cert :=
  bitblastPref4Arm64Cert.append bitblastCertArm64S5 (mod := bitblastFlatMod)
    (by exact (List.take_append_drop 54 bitblastFlatMod.fns).symm) (by t_kernel_rfl)

@[expose] noncomputable def bitblastArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      bitblastLinkedMod [] [] 0 2048 :=
  kissatStubArm64Cert.append bitblastTailArm64Cert
    bitblastLinkedMod_fns_flat_eq (by t_kernel_rfl)

private theorem bitblastLinkedMod_arm64_legal_check :
    checkLegalSigAll armLegalTarget bitblastLinkedMod.fns = true := by
  t_kernel_rfl

theorem bitblastArm64_legalSigAll : LegalSigAll armLegalTarget bitblastLinkedMod.fns :=
  legalSigAll_of_check bitblastLinkedMod_arm64_legal_check

theorem bitblastArm64_bv_solve_bytes_fnSpec [hh : armTarget.mach.Host]
    (k₀ : Nat) (hc : bitblastArm64Cert.code.IsInfixAt hh.prog k₀)
    (hu : armTarget.LabelsUnique hh) :
    armTarget.Defined hh "bv_solve_bytes" ∧
    armTarget.FnSpec hh "bv_solve_bytes"
      (bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (bitblastArm64Cert.bound "bv_solve_bytes") 0 :=
  bitblast_bv_solve_bytes_fnSpec_of bitblastArm64Cert bitblastArm64_legalSigAll hh k₀ hc hu

theorem bitblastArm64_host_bv_solve_bytes_fnSpec :
    armTarget.Defined bitblastArm64Cert.host "bv_solve_bytes" ∧
    armTarget.FnSpec bitblastArm64Cert.host "bv_solve_bytes"
      (bitblastLinkedEnv "bv_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (bitblastArm64Cert.bound "bv_solve_bytes") 0 :=
  bitblast_host_bv_solve_bytes_fnSpec_of bitblastArm64Cert bitblastArm64_legalSigAll

theorem bitblastArm64_bv_solve_bytes_unsat_sound [hh : armTarget.mach.Host]
    (k₀ : Nat) (hc : bitblastArm64Cert.code.IsInfixAt hh.prog k₀)
    (hu : armTarget.LabelsUnique hh)
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hargs : armTarget.ArgsIn (as := [i64, i64, i64, i64, i64])
      (progPtr, progLen, workPtr, workCap, fuel, ()) s)
    (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (bitblastArm64Cert.bound "bv_solve_bytes"))
        (bitblastArm64Cert.bound "bv_solve_bytes") ⋆ R) :
    Eventually (step1 hh.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ m',
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
          (st.data.regs.X0.toBitVec = 20#64 →
            ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            st.data.regs.X0.toBitVec = 20#64) ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (bitblastArm64Cert.bound "bv_solve_bytes"))
              (bitblastArm64Cert.bound "bv_solve_bytes") ⋆ R))
      ⟨s, Labels.label! "bv_solve_bytes"⟩ :=
  eventually_weaken _ _ _ _ (fun _ ⟨hpc, ⟨hcs, hsp'⟩, hrest⟩ => ⟨hpc, hcs, hsp', hrest⟩)
    (bitblast_unsat_of_abi arm64KissatAbi hh (bitblastArm64_bv_solve_bytes_fnSpec k₀ hc hu).2
      progPtr progLen workPtr workCap fuel progBytes m Rm R s ra hplen hm hargs ⟨hra, hsp⟩ hmem)

theorem bitblastArm64_host_bv_solve_bytes_unsat_sound
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hargs : armTarget.ArgsIn (as := [i64, i64, i64, i64, i64])
      (progPtr, progLen, workPtr, workCap, fuel, ()) s)
    (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (bitblastArm64Cert.bound "bv_solve_bytes"))
        (bitblastArm64Cert.bound "bv_solve_bytes") ⋆ R) :
    Eventually (armTarget.mach.step bitblastArm64Cert.host)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ m',
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
          (st.data.regs.X0.toBitVec = 20#64 →
            ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            st.data.regs.X0.toBitVec = 20#64) ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (bitblastArm64Cert.bound "bv_solve_bytes"))
              (bitblastArm64Cert.bound "bv_solve_bytes") ⋆ R))
      (armTarget.mach.mkState s
        (armTarget.mach.labelAddr bitblastArm64Cert.host "bv_solve_bytes")) :=
  bitblastArm64_bv_solve_bytes_unsat_sound (hh := bitblastArm64Cert.host) 0
    bitblastArm64Cert.code_infix_host bitblastArm64Cert.labelsUnique
    progPtr progLen workPtr workCap fuel progBytes m Rm R s ra hplen hm hargs hra hsp hmem

theorem bitblastArm64_nv_unsat_run :
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvSlabPtr, nvProgLen, nvSlabWorkPtr, nvWorkCap, nvFuel, ())
    Eventually (armTarget.mach.step bitblastArm64Cert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (armTarget.mach.mkState
        (armInit.initState (bitblastArm64Cert.bound "bv_solve_bytes") nvSlabBytes args)
        (armTarget.mach.labelAddr bitblastArm64Cert.host "bv_solve_bytes")) :=
  bitblast_nv_unsat_run_of bitblastArm64Cert armInit bitblastArm64_host_bv_solve_bytes_fnSpec.2
    (by decide) (by decide)

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``bitblastLinkedMod_arm64_legal_check, ``bitblastArm64_legalSigAll,
  ``bitblastArm64_bv_solve_bytes_fnSpec, ``bitblastArm64_host_bv_solve_bytes_fnSpec,
  ``bitblastArm64_bv_solve_bytes_unsat_sound, ``bitblastArm64_host_bv_solve_bytes_unsat_sound,
  ``bitblastArm64_nv_unsat_run]

end LeanQbeTest.T.BitblastCertArm64
