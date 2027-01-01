/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Bmc.Build.CertCommon
public import LeanQbe.T.Examples.Cec.Build.Arm64.BmcLinked
public import LeanQbe.T.Examples.Cec.Build.Arm64.BmcEmitData
public import LeanQbe.T.Arm64.Examples.BenchWindow
public import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas

/-!
# Standalone Closed AArch64 ELF-Object & Machine Certificate for `aig_bmc`
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AigerBmcCert

open Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Link
open LeanQbe.T.Examples.Cec.BmcLinkedBridge
open LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Arm64.BmcLinked
open LeanQbe.T.Examples.Cec.Bmc.Build.CertCommon

public section

/-- All `580` functions in `bmcMod` satisfy `armLegalTarget`. -/
theorem bmc_arm64_legalSigAll : LegalSigAll armLegalTarget bmcMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound on `"aig_bmc"` fits cleanly inside `4096 B`. -/
theorem bmc_arm64_bound_le : bmcCert.bound "aig_bmc" ≤ 4096 :=
  bmc_bound_le

/-- Stack bound on `"aig_bmc"` fits within `armInit`'s default `2048 B` slab. -/
theorem bmc_arm64_bound_le_2048 : bmcCert.bound "aig_bmc" ≤ 2048 :=
  bmc_bound_le_2048

/-- Concrete entry stack frame size emitted for AArch64 `"aig_bmc"`. -/
theorem bmc_arm64_bound_eq : bmcCert.bound "aig_bmc" = 2000 :=
  bmc_bound_eq

/-- Every function's frame size fits within `4096 B`. -/
theorem bmc_arm64_bounds_le : (bmcCert.bounds.all fun p => p.2.ble 4096) = true :=
  bmc_bounds_le

/-- Standalone `compileModule` emission identity reproducing `bmcCert.code`. -/
theorem bmc_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
      LeanQbe.T.Examples.Cec.Build.Arm64.BmcEmitData.fns
      LeanQbe.T.Examples.Cec.Build.Arm64.BmcEmitData.hints =
      Except.ok (bmcCert.code, bmcCert.bounds) :=
  bmc_emit_eq

/-- Closed-object AArch64 ELF lowering soundness for `bmcCert.code`. -/
theorem bmc_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals bmcCert.code false true = Except.ok lm)
    (hno : lm.relocs = []) :
    ∃ choices,
      assembleArm64 bmcCert.code choices = Except.ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (List.map Prod.fst lm.blob.labels).Nodup ∧
      DirsBytesSound choices lm.blob.bytes (AsmV2.lookupLabel lm.blob.labels)
        (AsmV2.lookupPoolAddr lm.blob) bmcCert.code 0 ∧
      ∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s] :=
  lowerDirectives_closed_sound globals bmcCert.code false true lm h hno

/-- Host-parametric `armTarget.Defined ∧ armTarget.FnSpec` for `"aig_bmc"`. -/
theorem bmc_arm64_fnSpec [hh : Host] (k₀ : Nat) (hc : bmcCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    armTarget.Defined hh "aig_bmc" ∧
      armTarget.FnSpec hh "aig_bmc" (aigBmcLinkedEnv "aig_bmc" [i64, i64, i64] [i64])
        (bmcCert.bound "aig_bmc") 0 :=
  bmc_fnSpec_of_target arm64ArchTarget bmcCert hh k₀ hc hu

/-- Full three-way host-parametric machine soundness of `"aig_bmc"`. -/
theorem bmc_arm64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : bmcCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (bmcCert.bound "aig_bmc"))
        (bmcCert.bound "aig_bmc") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = bmcAccept64 ∨
          (st.data.regs.getXReg .X0).toBitVec = bmcSat64 ∨
          (st.data.regs.getXReg .X0).toBitVec = bmcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (bmcCert.bound "aig_bmc"))
              (bmcCert.bound "aig_bmc") ⋆ R) st.data.dmem) ∧
        ((st.data.regs.getXReg .X0).toBitVec = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧ g.SafeUpTo d.prop.toNat d.k.toNat) ∧
        ((st.data.regs.getXReg .X0).toBitVec = bmcSat64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "aig_bmc")) :=
  bmc_sound_of_target arm64ArchTarget bmcCert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d aigBs
    hintsBs workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- Host-parametric `k`-induction base soundness of `"aig_bmc"`. -/
theorem bmc_arm64_safe_kIndBase [hh : Host] (k₀ : Nat)
    (hc : bmcCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (bmcCert.bound "aig_bmc"))
        (bmcCert.bound "aig_bmc") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            KIndBase (g.monitor d.prop.toNat) (zeroCirc g.base.I) rfl rfl (fun _ _ => True)
              (d.k.toNat + 1)))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "aig_bmc")) :=
  bmc_safe_kIndBase_of_target arm64ArchTarget bmcCert hh k₀ hc hu s ra descPtr hintsPtr hintsLen
    d aigBs hintsBs workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- `NV-1` non-vacuity: running `bmcCert.host` on `bmcNvSafeCase` (`k = 2`) returns `20#64`. -/
theorem bmc_arm64_nv_safe_run :
    Eventually (armTarget.mach.step bmcCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = bmcAccept64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧ bmcNvG.SafeUpTo 0 2)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (bmcCert.bound "aig_bmc") bmcNvSafeCase.slabBytes
          (bmcNvDescPtr, bmcNvSafeCase.hintsPtr, BitVec.ofNat 64 bmcNvSafeCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr bmcCert.host "aig_bmc")) :=
  bmc_nv_safe_run_of_target arm64ArchTarget bmcCert
    (show bmcCert.bound "aig_bmc" ≤ arm64ArchTarget.abi.maxStack from bmc_bound_le_2048)

/-- `NV-1` non-vacuity: running `bmcCert.host` on `bmcNvCexCase` (`k = 3`) returns `10#64`. -/
theorem bmc_arm64_nv_cex_run :
    Eventually (armTarget.mach.step bmcCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = bmcSat64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧ ∃ t ≤ 3, bmcNvG.BadReachableAt 0 t)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (bmcCert.bound "aig_bmc") bmcNvCexCase.slabBytes
          (bmcNvDescPtr, bmcNvCexCase.hintsPtr, BitVec.ofNat 64 bmcNvCexCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr bmcCert.host "aig_bmc")) :=
  bmc_nv_cex_run_of_target arm64ArchTarget bmcCert
    (show bmcCert.bound "aig_bmc" ≤ arm64ArchTarget.abi.maxStack from bmc_bound_le_2048)

end

end LeanQbe.T.Arm64.AigerBmcCert
