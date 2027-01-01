/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Bmc.Build.CertCommon
public import LeanQbe.T.Examples.Cec.Build.Amd64.BmcLinked
public import LeanQbe.T.Examples.Cec.Build.Amd64.BmcEmitData
public import LeanQbe.T.Amd64.Examples.BenchWindow
public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.FlatLemmas

/-!
# Standalone Closed x86-64 ELF-Object & Machine Certificate for `aig_bmc`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AigerBmcCert

open Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Link
open LeanQbe.T.Examples.Cec.BmcLinkedBridge
open LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Amd64.BmcLinked
open LeanQbe.T.Examples.Cec.Bmc.Build.CertCommon

public section

/-- All `580` functions in `bmcMod` satisfy `x64LegalTarget`. -/
theorem bmc_x64_legalSigAll : LegalSigAll x64LegalTarget bmcMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound on `"aig_bmc"` fits cleanly inside `4096 B`. -/
theorem bmc_x64_bound_le : bmcCert.bound "aig_bmc" ≤ 4096 :=
  bmc_bound_le

/-- Concrete entry stack frame size emitted for x86-64 `"aig_bmc"`. -/
theorem bmc_x64_bound_eq : bmcCert.bound "aig_bmc" = 2104 :=
  bmc_bound_eq

/-- Every function's frame size fits within `4096 B`. -/
theorem bmc_x64_bounds_le : (bmcCert.bounds.all fun p => p.2.ble 4096) = true :=
  bmc_bounds_le

/-- Standalone `compileModule` emission identity reproducing `bmcCert.code`. -/
theorem bmc_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
      LeanQbe.T.Examples.Cec.Build.Amd64.BmcEmitData.fns
      LeanQbe.T.Examples.Cec.Build.Amd64.BmcEmitData.hints =
      Except.ok (bmcCert.code, bmcCert.bounds) :=
  bmc_emit_eq

/-- Closed-object x86-64 ELF lowering soundness for `bmcCert.code`. -/
theorem bmc_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals bmcCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc,
      assembleX64With rc bmcCert.code none = .ok (Asm.CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := Asm.CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc bmcCert.code baseAddr
      let exe := layout.apply bmcCert.code
      (∃ hsmall : exe.sizeBefore bmcCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host bmcCert.code layout hsmall)) ∧
      Asm.CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        bmcCert.code layout blob :=
  lowerDirectives_closed_sound globals bmcCert.code true lm h hno baseAddr

/-- Host-parametric `x64Target.Defined ∧ x64Target.FnSpec` for `"aig_bmc"`. -/
theorem bmc_x64_fnSpec [hh : Host] (k₀ : Nat) (hc : bmcCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "aig_bmc" ∧
      x64Target.FnSpec hh "aig_bmc" (aigBmcLinkedEnv "aig_bmc" [i64, i64, i64] [i64])
        (bmcCert.bound "aig_bmc") 0 :=
  bmc_fnSpec_of_target x64ArchTarget4K bmcCert hh k₀ hc hu

/-- Full three-way host-parametric machine soundness of `"aig_bmc"`. -/
theorem bmc_x64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : bmcCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (bmcCert.bound "aig_bmc"))
          (bmcCert.bound "aig_bmc") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = bmcAccept64 ∨ st.data.regs.get64 .rax = bmcSat64 ∨
          st.data.regs.get64 .rax = bmcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (bmcCert.bound "aig_bmc"))
              (bmcCert.bound "aig_bmc" + 8) ⋆ R) st.data.dmem) ∧
        (st.data.regs.get64 .rax = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧ g.SafeUpTo d.prop.toNat d.k.toNat) ∧
        (st.data.regs.get64 .rax = bmcSat64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "aig_bmc")) :=
  bmc_sound_of_target x64ArchTarget4K bmcCert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d aigBs
    hintsBs workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- Host-parametric `k`-induction base soundness of `"aig_bmc"`. -/
theorem bmc_x64_safe_kIndBase [hh : Host] (k₀ : Nat)
    (hc : bmcCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr hintsPtr hintsLen : BitVec 64)
    (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (h0 : s.regs.get64 .rdi = descPtr) (h1 : s.regs.get64 .rsi = hintsPtr)
    (h2 : s.regs.get64 .rdx = hintsLen)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0) (hnonzero : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat) (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcFootprint descPtr hintsPtr d aigBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (bmcCert.bound "aig_bmc"))
          (bmcCert.bound "aig_bmc") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = bmcAccept64 →
          ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            KIndBase (g.monitor d.prop.toNat) (zeroCirc g.base.I) rfl rfl (fun _ _ => True)
              (d.k.toNat + 1)))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "aig_bmc")) :=
  bmc_safe_kIndBase_of_target x64ArchTarget4K bmcCert hh k₀ hc hu s ra descPtr hintsPtr hintsLen
    d aigBs hintsBs workBs R h0 h1 h2 hsp hnonzero hA hH hC hm

/-- `NV-1` non-vacuity: running `bmcCert.host` on `bmcNvSafeCase` (`k = 2`) returns `20#64`. -/
theorem bmc_x64_nv_safe_run :
    Eventually (x64Target.mach.step bmcCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = bmcAccept64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧ bmcNvG.SafeUpTo 0 2)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (bmcCert.bound "aig_bmc") bmcNvSafeCase.slabBytes
          (bmcNvDescPtr, bmcNvSafeCase.hintsPtr, BitVec.ofNat 64 bmcNvSafeCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr bmcCert.host "aig_bmc")) :=
  bmc_nv_safe_run_of_target x64ArchTarget4K bmcCert
    (show bmcCert.bound "aig_bmc" ≤ x64ArchTarget4K.abi.maxStack from bmc_bound_le)

/-- `NV-1` non-vacuity: running `bmcCert.host` on `bmcNvCexCase` (`k = 3`) returns `10#64`. -/
theorem bmc_x64_nv_cex_run :
    Eventually (x64Target.mach.step bmcCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = bmcSat64 ∧
        parseAiger19 bmcNvAigBs = some bmcNvG ∧ ∃ t ≤ 3, bmcNvG.BadReachableAt 0 t)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (bmcCert.bound "aig_bmc") bmcNvCexCase.slabBytes
          (bmcNvDescPtr, bmcNvCexCase.hintsPtr, BitVec.ofNat 64 bmcNvCexCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr bmcCert.host "aig_bmc")) :=
  bmc_nv_cex_run_of_target x64ArchTarget4K bmcCert
    (show bmcCert.bound "aig_bmc" ≤ x64ArchTarget4K.abi.maxStack from bmc_bound_le)

end

end LeanQbe.T.Amd64.AigerBmcCert
