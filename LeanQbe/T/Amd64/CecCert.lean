/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Cec.LinkedPlanBridge
public import LeanQbe.T.Examples.Cec.Build.Amd64.Linked
import LeanQbe.T.Amd64.KissatAbi
import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# SysV x64 End-to-End Certificate for SAT-Only CEC v2 (`Amd64.CecCert`)

Derives host-generic `Defined` + `FnSpec`, concrete Kraken x64 `Eventually` accept (`%rax = 20#64 →
MiterEquiv`) and counterexample (`%rax = 10#64 → MiterNonEquiv`) soundness, and closed
concrete-host machine-code non-vacuity runs (`cec_x64_nv_accept_run`, `cec_x64_nv_cex_run`)
directly from the zero-recompilation modular certificate `Cec.Build.Amd64.Linked.cecCert`
(`KLinked.kbCoreCert.append Core.cecCoreLC`, `523` fns, `0` externs, `0` exits, `0` `ModuleOk`
hypotheses), together with kernel-proven `cec_x64_emit_eq` bridging `EmitData.{fns, hints}` to
`cecCert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.CecCert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.BenchmarkCertKit Kraken
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.LinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Amd64

/-- Static signature legality for `Linked.cecMod` (`523` fns) under `x64LegalTarget`. -/
theorem cec_x64_legalSigAll : LegalSigAll x64LegalTarget Linked.cecMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_x64_bound_le : Linked.cecCert.bound "cec_check_bytes" ≤ 4096 :=
  Linked.cec_bound_le

/-- Exact stack bound (`2056` B, `≤ 4096` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_x64_bound_eq : Linked.cecCert.bound "cec_check_bytes" = 2056 :=
  Linked.cec_bound_eq

/-- Whole-module stack bound check (`≤ 4096` B across all `523` functions). -/
theorem cec_x64_bounds_le : Linked.cecCert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  Linked.cec_bounds_le

/-- Kernel-proven emission equality tying `EmitData.{fns, hints}` to `Linked.cecCert`. -/
theorem cec_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        EmitData.fns EmitData.hints =
      Except.ok (Linked.cecCert.code, Linked.cecCert.bounds) :=
  Linked.cec_emit_eq

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_bytes"` from `Linked.cecCert`. -/
theorem cec_x64_fnSpec
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_bytes" ∧
      x64Target.FnSpec hh "cec_check_bytes" cecCheckBytesSpec
        (Linked.cecCert.bound "cec_check_bytes") 0 :=
  cec_check_bytes_fnSpec_of_plan_cert x64KissatAbi Linked.cecCert cec_x64_legalSigAll hh k₀ hc hu

/-- Arbitrary-host SysV x64 combined accept + counterexample soundness + framing for
`Linked.cecCert` (`%rax ∈ {20#64, 10#64, 0#64}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`). -/
theorem cec_x64_sound_of_host
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr)
    (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr)
    (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = workPtr)
    (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
          (Linked.cecCert.bound "cec_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (st.data.regs.get64 .rax = 20#64 ∨
            st.data.regs.get64 .rax = 10#64 ∨
            st.data.regs.get64 .rax = 0#64) ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (st.data.regs.get64 .rax = 10#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label "cec_check_bytes"⟩ :=
  cec_check_bytes_sound_of_plan_cert x64BenchAbi Linked.cecCert cec_x64_legalSigAll hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Arbitrary-host SysV x64 accept soundness (`%rax = 20#64 → MiterEquiv`) + framing for
`Linked.cecCert`. -/
theorem cec_x64_accept_sound
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr)
    (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr)
    (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = workPtr)
    (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
          (Linked.cecCert.bound "cec_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label "cec_check_bytes"⟩ :=
  cec_check_bytes_accept_sound_of_plan_cert x64BenchAbi Linked.cecCert cec_x64_legalSigAll
    hh k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Arbitrary-host SysV x64 counterexample soundness (`%rax = 10#64 → MiterNonEquiv`) + framing for
`Linked.cecCert`. -/
theorem cec_x64_cex_sound
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr)
    (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr)
    (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = workPtr)
    (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
          (Linked.cecCert.bound "cec_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label "cec_check_bytes"⟩ :=
  cec_check_bytes_cex_sound_of_plan_cert x64BenchAbi Linked.cecCert cec_x64_legalSigAll
    hh k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

private theorem x64InitMem_entry_4K (n : Nat) (ra : Int64) (bs : List UInt8)
    (hn : n ≤ 4096) (hbs : bs.length ≤ 8192) :
    x64InitMem n ra bs =⋆
      Eq (bs.At 0x1000#64) ⋆ x64Target.Entry 0x0ff8#64 ra n ⋆ Std.ExtHashMap.emp := by
  let raBytes : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
  have hra : raBytes.length = 8 := Int.toBytes_length 8 _
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have hsp : (0x0ff8#64 - BitVec.ofNat 64 n) + BitVec.ofNat 64 n = 0x0ff8#64 :=
    BitVec.sub_add_cancel _ _
  have h1000 : (0x0ff8#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x1000#64 := by decide
  have hlen1 : (stackZeros n).length + (raBytes ++ bs).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, hra]
    exact Nat.le_trans (Nat.add_le_add hn (Nat.add_le_add_left hbs 8)) (by decide)
  have hlen2 : raBytes.length + bs.length ≤ 2 ^ 64 := by
    rw [hra]
    exact Nat.le_trans (Nat.add_le_add_left hbs 8) (by decide)
  have h1 : Eq ((stackZeros n ++ (raBytes ++ bs)).At (0x0ff8#64 - BitVec.ofNat 64 n)) =
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆
        Eq ((raBytes ++ bs).At 0x0ff8#64)) := by
    have e := Mem.At_append_sep (stackZeros n) (raBytes ++ bs) (0x0ff8#64 - BitVec.ofNat 64 n) hlen1
    rwa [hzs, hsp] at e
  have h2 : Eq ((raBytes ++ bs).At 0x0ff8#64) =
      (Eq (raBytes.At 0x0ff8#64) ⋆ Eq (bs.At 0x1000#64)) := by
    have e := Mem.At_append_sep raBytes bs 0x0ff8#64 hlen2
    rwa [hra, h1000] at e
  have hmem : (Eq (bs.At 0x1000#64) ⋆
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆ Eq (raBytes.At 0x0ff8#64)) ⋆
      Std.ExtHashMap.emp) (x64InitMem n ra bs) := by
    rw [Std.ExtHashMap.sep_emp]
    refine sep_cast (show Eq (x64InitMem n ra bs) (x64InitMem n ra bs) from rfl) ?_
    change Eq ((stackZeros n ++ raBytes ++ bs).At (0x0ff8#64 - BitVec.ofNat 64 n)) = _
    rw [List.append_assoc, h1, h2]
    ac_rfl
  have hsub : ∀ m, (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆
      Eq (raBytes.At 0x0ff8#64)) m → x64Target.Entry 0x0ff8#64 ra n m := by
    intro m hm
    dsimp only [Target.Entry, x64Target, x64FrameTarget, x64FramePreds]
    exact sep_mono (fun _ hm' => ⟨stackZeros n, hzs, hm'.symm⟩) hm
  exact sep_mono_mid hsub hmem

private noncomputable def x64Init4K : TargetInit x64Target 4096 8192 where
  sp0 := x64Init.sp0
  ra0 := x64Init.ra0
  ret0 := x64Init.ret0
  arg0 := x64Init.arg0
  initState := x64Init.initState
  get_sp := x64Init.get_sp
  argsIn := x64Init.argsIn
  raReg := x64Init.raReg
  spEntry := x64Init.spEntry
  mem_entry n bs {_} _ hn hbs := x64InitMem_entry_4K n 0x1234 bs hn hbs
  retsIn_singleton := x64Init.retsIn_singleton
  argsIn_singleton := x64Init.argsIn_singleton

@[reducible] private noncomputable def x64BenchAbi4K : BenchAbi where
  T := x64BenchAbi.T
  L := x64BenchAbi.L
  lt := x64BenchAbi.lt
  hcl := x64BenchAbi.hcl
  maxStack := 4096
  maxMem := 8192
  init := x64Init4K
  legalSig_i64 := x64BenchAbi.legalSig_i64
  assignArgs_i64 := x64BenchAbi.assignArgs_i64
  argAt := x64BenchAbi.argAt
  stackPre := x64BenchAbi.stackPre
  exitSpOk := x64BenchAbi.exitSpOk
  entryFrame := x64BenchAbi.entryFrame
  exitFrame := x64BenchAbi.exitFrame
  initExitFrame := x64BenchAbi.initExitFrame
  calleeSavedOk := x64BenchAbi.calleeSavedOk
  spRestored := x64BenchAbi.spRestored
  retGpr := x64BenchAbi.retGpr
  argsIn_1 := x64BenchAbi.argsIn_1
  argsIn_2 := x64BenchAbi.argsIn_2
  argsIn_3 := x64BenchAbi.argsIn_3
  argsIn_5 := x64BenchAbi.argsIn_5
  argsIn_6 := x64BenchAbi.argsIn_6
  raReg_spEntry_of_stackPre := x64BenchAbi.raReg_spEntry_of_stackPre
  entry_of_entryFrame := x64BenchAbi.entry_of_entryFrame
  exitFrame_of_exit := x64BenchAbi.exitFrame_of_exit
  initExitFrame_of_exit := x64BenchAbi.initExitFrame_of_exit
  calleeSavedOk_of_restored := x64BenchAbi.calleeSavedOk_of_restored
  spRestored_of_restored := x64BenchAbi.spRestored_of_restored
  retGpr_eq_of_retsIn := x64BenchAbi.retGpr_eq_of_retsIn
  arg0_eq_of_argsIn := x64BenchAbi.arg0_eq_of_argsIn
  exitSpOk_of_spEntry := x64BenchAbi.exitSpOk_of_spEntry

/-- Closed concrete-host SysV x64 accepting (`%rax = 20#64`) non-vacuity run on
`Linked.cecCert.host` for `nvProbBs` (`0`-gate equivalent miter, empty hints, `640` B workspace). -/
theorem cec_x64_nv_accept_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes") nvSlabBytes args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  cec_check_bytes_nv_accept_run_of_plan_cert x64BenchAbi4K Linked.cecCert cec_x64_legalSigAll
    cec_x64_bound_le

/-- Closed concrete-host SysV x64 counterexample (`%rax = 10#64`) non-vacuity run on
`Linked.cecCert.host` for `nvBadProbBs` + `nvCexHintsBs` (`0`-gate non-equivalent miter). -/
theorem cec_x64_nv_cex_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 10#64 ∧
        ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes") nvCexSlabBytes args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  cec_check_bytes_nv_cex_run_of_plan_cert x64BenchAbi4K Linked.cecCert cec_x64_legalSigAll
    cec_x64_bound_le

end LeanQbe.T.Amd64.CecCert
