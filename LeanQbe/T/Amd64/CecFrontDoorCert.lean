/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
public import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorLinked
public import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorEmitData
public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas

/-!
# Certified SysV x86-64 Front-Door Linked Theorem Surface (`Amd64.CecFrontDoorCert`)

Specializes `FrontDoorLinkedBridge` to `x64Target` + zero-recomp `FrontDoorLinked.cecFdCert`
(`543` fns, `maxBound = 4096`, stack bound `"cec_check_aiger_pair" = 2104` B), together with:
- `cecFd_x64_emit_eq`: kernel `compileModule` equality for computable `FrontDoorEmitData`
  (`fns`, `hints`).
- `cecFd_x64_obj_sound`: closed-module (`loopAlign = false`, `relocs = []`) `.text` byte provenance
  via `AsmV2.lowerDirectives_closed_sound`.
- `cecFd_x64_sound_of_host` / `accept_sound` / `cex_sound`: arbitrary-host `Eventually` theorems.
- `cecFd_x64_nv_{comb,cex,seq}_run`: closed `x64Init4K` machine-code witnesses (`20#64` / `10#64`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.CecFrontDoorCert

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
open LeanQbe.T.Examples.Cec.Build.Amd64

/-- All `543` function signatures in `FrontDoorLinked.cecFdMod` satisfy `x64LegalTarget`. -/
theorem cecFd_x64_legalSigAll : LegalSigAll x64LegalTarget FrontDoorLinked.cecFdMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_x64_bound_le : FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" ≤ 4096 :=
  FrontDoorLinked.cecFd_bound_le

/-- Exact stack bound (`2104` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_x64_bound_eq : FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" = 2104 :=
  FrontDoorLinked.cecFd_bound_eq

/-- Whole-module stack bound check (`≤ 4096` B across all `543` functions). -/
theorem cecFd_x64_bounds_le :
    FrontDoorLinked.cecFdCert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  FrontDoorLinked.cecFd_bounds_le

/-- Kernel-proven emission equality tying `FrontDoorEmitData.{fns, hints}` to
`FrontDoorLinked.cecFdCert`. -/
theorem cecFd_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        FrontDoorEmitData.fns FrontDoorEmitData.hints =
      Except.ok (FrontDoorLinked.cecFdCert.code, FrontDoorLinked.cecFdCert.bounds) :=
  FrontDoorLinked.cecFd_emit_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` soundness of
`FrontDoorLinked.cecFdCert.code` on SysV x86-64. -/
theorem cecFd_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals FrontDoorLinked.cecFdCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc FrontDoorLinked.cecFdCert.code none =
          .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc FrontDoorLinked.cecFdCert.code baseAddr
      let exe := Kraken.Layout.apply layout FrontDoorLinked.cecFdCert.code
      (∃ hsmall : exe.sizeBefore FrontDoorLinked.cecFdCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host FrontDoorLinked.cecFdCert.code layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        FrontDoorLinked.cecFdCert.code layout blob :=
  lowerDirectives_closed_sound globals FrontDoorLinked.cecFdCert.code true lm h hno baseAddr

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
    have e := Mem.At_append_sep (stackZeros n) (raBytes ++ bs) (0x0ff8#64 - BitVec.ofNat 64 n)
      hlen1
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

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_aiger_pair"` from `cecFdCert`. -/
theorem cecFd_x64_fnSpec
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_aiger_pair" ∧
      x64Target.FnSpec hh "cec_check_aiger_pair"
        (cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64])
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") 0 :=
  cec_fd_fnSpec_of_linked_cert x64BenchAbi4K FrontDoorLinked.cecFdCert hh k₀ hc hu

/-- Arbitrary-host SysV x86-64 machine soundness for `cec_check_aiger_pair`:
`20#64 → TraceEquiv` under `rm.toRegCorr`, `10#64 → MiterNonEquiv`, `0#64` reject. -/
theorem cecFd_x64_sound_of_host
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr)
    (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R)) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 ∨
          st.data.regs.get64 .rax = fdSat64 ∨
          st.data.regs.get64 .rax = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (st.data.dmem =⋆
            fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64
              (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
              (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" + 8) ⋆ R)) ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cec_fd_sound_of_linked_cert x64BenchAbi4K FrontDoorLinked.cecFdCert hh k₀ hc hu
    s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem

/-- SysV x86-64 accept soundness (`rax = 20#64` → sequential `TraceEquiv`). -/
theorem cecFd_x64_accept_sound
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr)
    (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R)) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cec_fd_accept_sound_of_linked_cert x64BenchAbi4K FrontDoorLinked.cecFdCert hh k₀ hc hu
    s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem

/-- Combinational (`L = 0`, empty RMAP) SysV x86-64 accept soundness (`rax = 20#64` →
`g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv, g0.evalComb iv = g1.evalComb iv`). -/
theorem cecFd_x64_comb_sound
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr)
    (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R)) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ g0 g1 : AigerSeq,
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            (g0.L = 0 ∧ g1.L = 0 →
              ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv)))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cec_fd_comb_sound_of_linked_cert x64BenchAbi4K FrontDoorLinked.cecFdCert hh k₀ hc hu
    s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs hintsBs workBs R
    hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmZero hHintsLen hWCapLen hmem

/-- SysV x86-64 counterexample soundness (`rax = 10#64` → `MiterNonEquiv`). -/
theorem cecFd_x64_cex_sound
    [hh : Host] (k₀ : Nat) (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr)
    (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R)) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  cec_fd_cex_sound_of_linked_cert x64BenchAbi4K FrontDoorLinked.cecFdCert hh k₀ hc hu
    s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem

/-- Closed `x64Init4K` machine-code non-vacuity witness: combinational `L = 0` accept (`20#64`)
on `FrontDoorLinked.cecFdCert.host`. -/
theorem cecFd_x64_nv_comb_run :
    Eventually (x64Target.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        st.data.regs.get64 .rax = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧
          parseAigerSeq combImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          MiterEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair")
          combNvCase.slabBytes
          (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  cec_fd_nv_comb_run_of_linked_cert x64BenchAbi4K FrontDoorLinked.cecFdCert cecFd_x64_bound_le

/-- Closed `x64Init4K` machine-code non-vacuity witness: combinational `L = 0` CEX (`10#64`)
on `FrontDoorLinked.cecFdCert.host`. -/
theorem cecFd_x64_nv_cex_run :
    Eventually (x64Target.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        st.data.regs.get64 .rax = fdSat64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧
          parseAigerSeq neImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          MiterNonEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair")
          neNvCase.slabBytes
          (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  cec_fd_nv_cex_run_of_linked_cert x64BenchAbi4K FrontDoorLinked.cecFdCert cecFd_x64_bound_le

/-- Closed `x64Init4K` machine-code non-vacuity witness: sequential `L = 1` accept (`20#64`)
with explicit `RMAP1` on `FrontDoorLinked.cecFdCert.host`. -/
theorem cecFd_x64_nv_seq_run :
    Eventually (x64Target.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        st.data.regs.get64 .rax = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
          parseAigerSeq seqGoldBs = some g0 ∧
          parseAigerSeq seqImplBs = some g1 ∧
          parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          g0.I = g1.I ∧ g0.O = g1.O ∧
          ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
            TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair")
          seqNvCase.slabBytes
          (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  cec_fd_nv_seq_run_of_linked_cert x64BenchAbi4K FrontDoorLinked.cecFdCert cecFd_x64_bound_le

end LeanQbe.T.Amd64.CecFrontDoorCert
