/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.CecFrontDoorCert

/-!
# Certified SysV x86-64 Front-Door AIGER Pair CEC Claims (`Claims.X64.CecFrontDoor`)

Self-contained audit entrypoint for LeanQBE's closed `576`-fn SysV x86-64 AIGER-pair
equivalence checker (`CecFrontDoor`):

* `section KeyDefinitions`: restates `x64Target.Defined`, `x64Target.FnSpec`, `TraceEquiv`,
  `AigerSeq.evalComb`, `MiterEquiv`, `MiterNonEquiv`, `bytesMem`, and `cecPairDescMem`.
* Stack & code emission guarantees (`cecFd_x64_bound_eq = 2168` B `≤ 4096` B across all
  `576` functions, `cecFd_x64_emit_eq`, `cecFd_x64_obj_sound`).
* Machine soundness (`cecFd_x64_sound_of_host`, `accept_sound`, `comb_sound`, `cex_sound`):
  returns `20 | 10 | 0`, `20#64 → TraceEquiv` under `(rm.toRegCorr g0.L g1.L hrm).Rel`,
  combinational `L = 0` corollary (`evalComb g0 iv = evalComb g1 iv`), `10#64 → MiterNonEquiv`.
* **Sequential scope**: sequential `TraceEquiv` is inductive 1-step-relation soundness under
  matching initial states; latch reset values (`latchReset`) are parsed by `parseAigerSeq` but
  not checked by `buildStepMiterOk`, and RMAP `piConsts` are part of the circuit spec
  (`toSeqCircuit rm.piConsts`). For `L > 0`, `10#64` witnesses 1-step miter non-equivalence.
* Closed `x64Init` machine execution witnesses (`cecFd_x64_nv_{comb,cex,seq}_run`).
* Enforces `<= std3` inline via `#guard_msgs in #print axioms` with `0` `LinkedCert`/`ModuleOk`
  hypotheses.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.CecFrontDoor

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.CecFrontDoorCert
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

public section

section KeyDefinitions

/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl
/-- `x64Target.FnSpec h sym spec n nX`: SysV execution satisfies `spec` on `n`-byte frame `R`. -/
theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    x64Target.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
        x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
        x64Target.frameSpec.spEntry (s.regs.get64 .rsp) →
        (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra n ⋆ R) →
        Eventually (step1 h.exe) (fun st =>
          (st.pc = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            x64Target.RetsIn rets st.data ∧ x64Target.Restored s st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ x64Target.Defined h sym' ∧
            st.pc = x64Target.mach.labelAddr h sym' ∧ x64Target.ArgsIn xs st.data ∧
            x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧
            ∃ (ra' : Int64) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧ x64Target.frameSpec.raReg st.data ra' ∧
              (st.data.dmem =⋆ Eq m' ⋆
                x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
          ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl
/-- Relational sequential trace equivalence `TraceEquiv`. -/
theorem TraceEquiv_def (gold impl : SeqCircuit) (hIn : impl.nIn = gold.nIn)
    (hOut : impl.nOut = gold.nOut) (R0 : Bits gold.nReg → Bits impl.nReg → Prop) :
    TraceEquiv gold impl hIn hOut R0 =
      ∀ (sG0 : Bits gold.nReg) (sI0 : Bits impl.nReg),
        gold.initOk sG0 → impl.initOk sI0 → R0 sG0 sI0 →
        ∀ (tr : Nat → Bits gold.nIn),
          let trI : Nat → Bits impl.nIn := fun t => Bits.cast hIn.symm (tr t)
          (∀ t, gold.assume (tr t) (stateAt gold sG0 tr t)) →
          (∀ t, impl.assume (trI t) (stateAt impl sI0 trI t)) →
          ∀ t : Nat,
            Bits.cast hOut (runTrace impl sI0 trI t).2 = (runTrace gold sG0 tr t).2 := rfl
/-- Combinational output vector `g.evalComb iv` (latches fixed to `Bits.zero g.L`). -/
theorem AigerSeq_evalComb_def (g : AigerSeq) (iv : Nat → Bool) :
    g.evalComb iv = List.ofFn (fun j : Fin g.O =>
      g.evalLit (fun i => iv i.val) (Bits.zero g.L) (g.outs.getD j.val 0)) := rfl
/-- Combinational equivalence of a dual-output AIG miter under every PI assignment `ρ`. -/
theorem MiterEquiv_def (m : CecMiter) :
    MiterEquiv m ↔ ∀ ρ : Nat → Bool, ∀ p ∈ m.outs, m.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.2 :=
  Iff.rfl
/-- Combinational non-equivalence: existence of a distinguishing PI assignment `ρ`. -/
theorem MiterNonEquiv_def (m : CecMiter) :
    MiterNonEquiv m ↔ ∃ ρ : Nat → Bool, MiterCounterexample m ρ := Iff.rfl
/-- Byte-array separation footprint `bytesMem ptr bs` at base address `ptr`. -/
theorem bytesMem_def (ptr : BitVec 64) (bs : List UInt8) :
    bytesMem ptr bs = array (t := i8) ptr (bs.map UInt8.toBitVec) := rfl
/-- `64`-byte `CecPairDesc` descriptor footprint `cecPairDescMem descPtr d`. -/
theorem cecPairDescMem_def (descPtr : BitVec 64) (d : CecPairDescState) :
    cecPairDescMem descPtr d = array64 descPtr d.u64s := rfl

end KeyDefinitions

/-- All `576` function signatures in `FrontDoorLinked.cecFdMod` satisfy `x64LegalTarget`. -/
theorem cecFd_x64_legalSigAll : LegalSigAll x64LegalTarget FrontDoorLinked.cecFdMod.fns :=
  CecFrontDoorCert.cecFd_x64_legalSigAll
/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_x64_bound_le : FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" ≤ 4096 :=
  CecFrontDoorCert.cecFd_x64_bound_le
/-- Exact stack bound (`2168` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_x64_bound_eq : FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" = 2168 :=
  CecFrontDoorCert.cecFd_x64_bound_eq
/-- Whole-module stack bound check (`≤ 4096` B across all `576` functions). -/
theorem cecFd_x64_bounds_le :
    FrontDoorLinked.cecFdCert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  CecFrontDoorCert.cecFd_x64_bounds_le

/-- Kernel-proven emission equality tying `FrontDoorEmitData.{fns, hints}` to
`FrontDoorLinked.cecFdCert`. -/
theorem cecFd_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        FrontDoorEmitData.fns FrontDoorEmitData.hints =
      Except.ok (FrontDoorLinked.cecFdCert.code, FrontDoorLinked.cecFdCert.bounds) :=
  CecFrontDoorCert.cecFd_x64_emit_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` byte provenance for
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
  CecFrontDoorCert.cecFd_x64_obj_sound globals lm h hno baseAddr

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_aiger_pair"` from `cecFdCert`. -/
theorem cecFd_x64_fnSpec [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_aiger_pair" ∧
      x64Target.FnSpec hh "cec_check_aiger_pair"
        (cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64])
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") 0 :=
  CecFrontDoorCert.cecFd_x64_fnSpec k₀ hc hu

/-- Arbitrary-host SysV x86-64 machine soundness (`20#64 → TraceEquiv`, `10#64 → MiterNonEquiv`,
`0#64` reject). -/
theorem cecFd_x64_sound_of_host [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr) (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆ fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R)) :
    Eventually (x64Target.mach.step hh)
      (fun st => x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 ∨ st.data.regs.get64 .rax = fdSat64 ∨
          st.data.regs.get64 .rax = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (st.data.dmem =⋆
            fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64
              (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
              (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" + 8) ⋆ R)) ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧ ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_x64_sound_of_host k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs rmapBs hintsBs workBs R hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmLen hHintsLen
    hWCapLen hmem

/-- SysV x86-64 accept soundness (`rax = 20#64` → sequential `TraceEquiv`). -/
theorem cecFd_x64_accept_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr) (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆ fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R)) :
    Eventually (x64Target.mach.step hh)
      (fun st => x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧ ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_x64_accept_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs
    rmapBs hintsBs workBs R hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem

/-- Combinational (`L = 0`, empty RMAP) SysV x86-64 accept soundness (`rax = 20#64` →
`g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv, g0.evalComb iv = g1.evalComb iv`). -/
theorem cecFd_x64_comb_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr) (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆ fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R)) :
    Eventually (x64Target.mach.step hh)
      (fun st => x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ g0 g1 : AigerSeq, parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            (g0.L = 0 ∧ g1.L = 0 → ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv)))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_x64_comb_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs
    hintsBs workBs R hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmZero hHintsLen hWCapLen hmem

/-- SysV x86-64 counterexample soundness (`rax = 10#64` → `MiterNonEquiv`). -/
theorem cecFd_x64_cex_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr) (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆ fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R)) :
    Eventually (x64Target.mach.step hh)
      (fun st => x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_x64_cex_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs
    rmapBs hintsBs workBs R hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem

/-- Closed `x64Init` non-vacuity witness: combinational `L = 0` accept (`rax = 20#64`). -/
theorem cecFd_x64_nv_comb_run :
    Eventually (x64Target.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq combImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") combNvCase.slabBytes
          (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_x64_nv_comb_run

/-- Closed `x64Init` non-vacuity witness: combinational `L = 0` CEX (`rax = 10#64`). -/
theorem cecFd_x64_nv_cex_run :
    Eventually (x64Target.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = fdSat64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq neImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterNonEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") neNvCase.slabBytes
          (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_x64_nv_cex_run

/-- Closed `x64Init` non-vacuity witness: sequential `L = 1` accept (`rax = 20#64`) with
explicit `RMAP1`. -/
theorem cecFd_x64_nv_seq_run :
    Eventually (x64Target.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
          parseAigerSeq seqGoldBs = some g0 ∧ parseAigerSeq seqImplBs = some g1 ∧
          parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          g0.I = g1.I ∧ g0.O = g1.O ∧
          ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
            TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") seqNvCase.slabBytes
          (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_x64_nv_seq_run

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_legalSigAll
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_bound_eq
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_obj_sound
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_fnSpec
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_accept_sound
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_comb_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_comb_sound
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_cex_sound
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_nv_comb_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_nv_comb_run
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_nv_cex_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_nv_cex_run
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_nv_seq_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecFrontDoor.cecFd_x64_nv_seq_run

end LeanQbe.Claims.X64.CecFrontDoor
