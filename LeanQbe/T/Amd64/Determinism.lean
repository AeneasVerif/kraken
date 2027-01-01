/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.KissatAbi
public import LeanQbe.T.Examples.Kissat.DetReloc.SolverSpec
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Full
public import LeanQbe.T.Examples.Bitblast.Src.Header
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
import LeanQbe.T.Amd64.KissatFidelity
import LeanQbe.T.Amd64.BitblastPlanFidelity
import LeanQbe.T.Examples.Kissat.DetReloc.Target
import LeanQbe.T.Examples.Bitblast.DetReloc.Target
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# SysV x86-64 Machine-Level Determinism Instantiations (`Amd64.Determinism`)

Thin ISA instantiations of Theorem B determinism over arbitrary `[hh : Host]`:
1. Kissat 4.0.4 (`454` fns, `Build.Amd64.Full.fullCert`): `kissat_solve_bytes_det_x64` & zero-work.
2. Bitblast + Kissat (`518` fns, `KLinked.kbCert`): `bv_solve_bytes_det_x64` & zero-work.
Shared `ArchKissatAbi` lifting combinators (`abi_det_pre`, `abi_det_post`) are also reused
by `Claims/X64/DeterminismVibesat.lean`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Determinism

open Std.ExtHashMap
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build.Amd64.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Kissat.KissatCertCommon (ArchKissatAbi)
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Bitblast.DetReloc

private theorem mem_sep_union_of_bytes {p1 p2 : BitVec 64} {b1 b2 : List UInt8}
    {E R : Mem 64 → Prop} {m : Mem 64}
    (h : (bytes p1 b1 ⋆ bytes p2 b2 ⋆ E ⋆ R) m) :
    (Eq ((b1.At p1).union (b2.At p2)) ⋆ E ⋆ R) m := by
  obtain ⟨m12e, mr, hu, hdj, hm12e, hmr⟩ := sep_iff.mp h
  obtain ⟨m12, me, hu12e, hdj12e, hm12, hme⟩ := sep_iff.mp hm12e
  obtain ⟨m1, m2, hu12, _, hm1, hm2⟩ := sep_iff.mp hm12
  change b1.At p1 = m1 at hm1
  change b2.At p2 = m2 at hm2
  subst hm1; subst hm2
  rw [← hu12] at hu12e hdj12e
  exact sep_iff.mpr ⟨m12e, mr, hu, hdj,
    sep_iff.mpr ⟨(b1.At p1).union (b2.At p2), me, hu12e, hdj12e, rfl, hme⟩, hmr⟩

private theorem mem_sep_mid_lift {Q₁ Q₂ : Mem 64 → Prop} {P R : Mem 64 → Prop} {m : Mem 64}
    (himp : ∀ ⦃x⦄, Q₁ x → Q₂ x) (h : (P ⋆ Q₁ ⋆ R) m) : (P ⋆ Q₂ ⋆ R) m := by
  obtain ⟨mpe, mr, hu, hdj, hmpe, hmr⟩ := sep_iff.mp h
  obtain ⟨mp, me, hu', hdj', hmp, hme⟩ := sep_iff.mp hmpe
  exact sep_iff.mpr ⟨mpe, mr, hu, hdj, sep_iff.mpr ⟨mp, me, hu', hdj', hmp, himp hme⟩, hmr⟩

/-- Lift `(P ⋆ abi.entryFrame s ra b ⋆ R) (abi.T.mach.mem s)` and register/stack preconditions
to `Target.ArgsIn`, `raReg`, `spEntry`, and `Target.Entry`. -/
theorem abi_det_pre (abi : ArchKissatAbi) {s : abi.T.mach.MData} {ra : abi.T.mach.Addr}
    {a0 a1 a2 a3 a4 : BitVec 64} {b : Nat} {P R : Mem 64 → Prop}
    (hargs : abi.args5Ok s a0 a1 a2 a3 a4) (hsp : abi.stackPre s ra)
    (hmem : (P ⋆ abi.entryFrame s ra b ⋆ R) (abi.T.mach.mem s)) :
    abi.T.ArgsIn (as := [i64, i64, i64, i64, i64]) (a0, a1, a2, a3, a4, ()) s ∧
    abi.T.frameSpec.raReg s ra ∧
    abi.T.frameSpec.spEntry (abi.T.mach.getGpr s abi.T.frame.sp) ∧
    (P ⋆ abi.T.Entry (abi.T.mach.getGpr s abi.T.frame.sp) ra b ⋆ R) (abi.T.mach.mem s) :=
  ⟨abi.argsIn_of_args5 hargs, (abi.raReg_spEntry_of_stackPre hsp).1,
    (abi.raReg_spEntry_of_stackPre hsp).2,
    mem_sep_mid_lift (fun _ h => abi.entry_of_entryFrame h) hmem⟩

/-- Lower target-level `RetsIn`, `Restored`, and `Target.Exit` frame back to concrete
`abi.retGpr`, `abi.calleeSpOk`, and `abi.exitFrame`. -/
theorem abi_det_post (abi : ArchKissatAbi) {s st_data : abi.T.mach.MData} {b : Nat}
    {ret : BitVec 64} {P R : Mem 64 → Prop} {m : Mem 64}
    (hrets : abi.T.RetsIn (bs := [i64]) (ret, ()) st_data)
    (hrest : abi.T.Restored s st_data)
    (hmem : (P ⋆ abi.T.Exit (abi.T.mach.getGpr s abi.T.frame.sp) b ⋆ R) m) :
    abi.retGpr st_data = ret ∧
    abi.calleeSpOk s st_data ∧
    (P ⋆ abi.exitFrame s b ⋆ R) m :=
  ⟨abi.retGpr_eq_of_retsIn hrets, abi.calleeSpOk_of_restored hrest,
    mem_sep_mid_lift (fun _ h => abi.exitFrame_of_exit h) hmem⟩

/-! ### 1. Kissat (`kissat_solve_bytes`, `454` fns, `fullCert`, arbitrary `Host`) -/

/-- Arbitrary-`Host` SysV x86-64 buffer-address-independent determinism for 454-fn Kissat
`fullCert`. -/
theorem kissat_solve_bytes_det_x64 :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        fullCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length workInit.length →
          s.regs.get64 .rdi = cnfPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 workInit.length →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit ⋆
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
              (fullCert.bound "kissat_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F cnfBytes workInit fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                (st.data.regs.get64 .rax = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes workInit fuel).2.1) ∧
                kissatScalarBytesEq workOut (F cnfBytes workInit fuel).2.2 ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
                    (fullCert.bound "kissat_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label! "kissat_solve_bytes"⟩ := by
  obtain ⟨solveDet, hdet⟩ := kissat_solve_bytes_det_of_cert fullCert KissatFidelity.legalSigAll
  let F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8 :=
    fun cb wi fl =>
      if h : cb.length + wi.length < 2 ^ 56 then
        let res := solveDet ⟨(cb, maskKissatScalars wi, fl),
          by rw [maskKissatScalars_length]; exact h⟩
        (res.1, res.2.2, res.2.1)
      else (0#64, [], [])
  refine ⟨F, fun [hh : Host] k₀ hc hu cnfPtr workPtr fuel cnfBytes workInit s ra R hbuf
      hrdi hrsi hrdx hrcx hr8 hsp hmem => ?_⟩
  have hfit : cnfBytes.length + workInit.length < 2 ^ 56 := hbuf.total_lt
  have hdj : DisjointBytes cnfPtr cnfBytes.length workPtr workInit.length :=
    disjointBytes_of_bytes_sep hbuf.in_fit hbuf.work_fit (by rw [sep_assoc] at hmem; exact hmem)
  have ⟨ha, hra, hsp', hmem'⟩ := abi_det_pre x64KissatAbi (ra := ra)
    ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩ hsp (mem_sep_union_of_bytes hmem)
  have hev := hdet hh k₀ hc hu cnfBytes workInit fuel cnfPtr workPtr hfit hbuf hdj s ra R ha
    hra hsp' hmem'
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, _, hrets, hrest, wOut, hwl, hmask, hmod, hmemOut⟩
  have ⟨hrax0, hcal, hmemOut'⟩ := abi_det_post x64KissatAbi hrets hrest hmemOut
  have hrax : st.data.regs.get64 .rax = (F cnfBytes workInit fuel).1 := by
    dsimp only [F]; simp only [hfit, ↓reduceDIte]; exact hrax0
  refine ⟨hpc, hrax, hcal.1, hcal.2, wOut, hwl, fun h10 => ?_, ?_, hmemOut'⟩
  · have h10' : (solveDet ⟨(cnfBytes, maskKissatScalars workInit, fuel),
        by rw [maskKissatScalars_length]; exact hfit⟩).1 = 10#64 := by
      have := hrax.symm.trans h10
      dsimp only [F] at this; simp only [hfit, ↓reduceDIte] at this; exact this
    dsimp only [F]; simp only [hfit, ↓reduceDIte]; exact hmod h10'
  · dsimp only [F]; simp only [hfit, ↓reduceDIte]
    rw [← hmask]; exact kissatScalarBytesEq_mask_self wOut

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization for
SysV x86-64 Kissat `fullCert`. -/
theorem kissat_solve_bytes_zero_work_det_x64 :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × List UInt8,
      ∀ [_hh : Host] (k₀ : Nat),
        fullCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length wlen →
          s.regs.get64 .rdi = cnfPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 wlen →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
              (fullCert.bound "kissat_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F cnfBytes wlen fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = wlen ∧
                (st.data.regs.get64 .rax = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes wlen fuel).2) ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
                    (fullCert.bound "kissat_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label! "kissat_solve_bytes"⟩ := by
  obtain ⟨F0, hdet⟩ := kissat_solve_bytes_det_x64
  refine ⟨fun cb wl fl =>
      ((F0 cb (List.replicate wl 0) fl).1, (F0 cb (List.replicate wl 0) fl).2.1),
    fun [_hh : Host] k₀ hc hu cnfPtr workPtr fuel cnfBytes wlen s ra R hbuf hrdi hrsi hrdx hrcx
      hr8 hsp hmem => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet k₀ hc hu cnfPtr workPtr fuel cnfBytes (List.replicate wlen 0) s ra R
    (by rw [hw_len]; exact hbuf) hrdi hrsi hrdx (by rw [hw_len]; exact hrcx) hr8 hsp hmem
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrax, hcal, hrsp, wOut, hwl, hmod, _, hmemOut⟩
  exact ⟨hpc, hrax, hcal, hrsp, wOut, hwl.trans hw_len, hmod, hmemOut⟩

/-! ### 2. Bitblast (`bv_solve_bytes`, `518` fns, `KLinked.kbCert`, arbitrary `Host`) -/

/-- Arbitrary-`Host` SysV x86-64 buffer-address-independent determinism for 518-fn Bitblast +
Kissat `KLinked.kbCert`. -/
theorem bv_solve_bytes_det_x64 :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        KLinked.kbCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (progPtr workPtr fuel : BitVec 64) (progBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk progPtr workPtr progBytes.length workInit.length →
          s.regs.get64 .rdi = progPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 progBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 workInit.length →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F progBytes workInit fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                (st.data.regs.get64 .rax = 10#64 →
                  readU64LE workOut 0 = (F progBytes workInit fuel).2.1 ∧
                  (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr workOut = (F progBytes workInit fuel).2.2)) ∧
                (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp -
                    BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
                    (KLinked.kbCert.bound "bv_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label! "bv_solve_bytes"⟩ := by
  obtain ⟨F, hdet⟩ :=
    bv_solve_bytes_det_of_cert KLinked.kbCert BitblastPlanFidelity.kb_x64_legalSigAll
  refine ⟨F, fun [hh : Host] k₀ hc hu progPtr workPtr fuel progBytes workInit s ra R hbuf
      hrdi hrsi hrdx hrcx hr8 hsp hmem => ?_⟩
  have ⟨ha, hra, hsp', hmem'⟩ := abi_det_pre x64KissatAbi (ra := ra)
    ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩ hsp hmem
  have hev := hdet hh k₀ hc hu progBytes workInit fuel progPtr workPtr hbuf s ra R ha hra hsp'
    hmem'
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrets, hrest, workOut, hwl, h10, hmemOut⟩
  have ⟨hrax, hcal, hmemOut'⟩ := abi_det_post x64KissatAbi hrets hrest hmemOut
  exact ⟨hpc, hrax, hcal.1, hcal.2, workOut, hwl, fun hr => h10 (hrax.symm.trans hr), hmemOut'⟩

/-- Zero-initialized work buffer (`workInit := List.replicate wlen 0`) specialization for
SysV x86-64 Bitblast + Kissat `KLinked.kbCert`. -/
theorem bv_solve_bytes_zero_work_det_x64 :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ [_hh : Host] (k₀ : Nat),
        KLinked.kbCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (progPtr workPtr fuel : BitVec 64) (progBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk progPtr workPtr progBytes.length wlen →
          s.regs.get64 .rdi = progPtr →
          s.regs.get64 .rsi = BitVec.ofNat 64 progBytes.length →
          s.regs.get64 .rdx = workPtr →
          s.regs.get64 .rcx = BitVec.ofNat 64 wlen →
          s.regs.get64 .r8 = fuel →
          (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes progPtr progBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            (region (s.regs.get64 .rsp - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F progBytes wlen fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = wlen ∧
                (st.data.regs.get64 .rax = 10#64 →
                  readU64LE workOut 0 = (F progBytes wlen fuel).2.1 ∧
                  (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr workOut = (F progBytes wlen fuel).2.2)) ∧
                (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp -
                    BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
                    (KLinked.kbCert.bound "bv_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label! "bv_solve_bytes"⟩ := by
  obtain ⟨F0, hdet⟩ := bv_solve_bytes_det_x64
  refine ⟨fun pb wl fl => F0 pb (List.replicate wl 0) fl,
    fun [hh : Host] k₀ hc hu progPtr workPtr fuel progBytes wlen s ra R hbuf hrdi hrsi hrdx hrcx
      hr8 hsp hmem => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet k₀ hc hu progPtr workPtr fuel progBytes (List.replicate wlen 0) s ra R
    (by rw [hw_len]; exact hbuf) hrdi hrsi hrdx (by rw [hw_len]; exact hrcx) hr8 hsp hmem
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrax, hcal, hrsp, wOut, hwl, h10, hmemOut⟩
  exact ⟨hpc, hrax, hcal, hrsp, wOut, hwl.trans hw_len, h10, hmemOut⟩

end LeanQbe.T.Amd64.Determinism
