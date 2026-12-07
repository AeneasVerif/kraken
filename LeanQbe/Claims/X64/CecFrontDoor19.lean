/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.CecFrontDoor19Cert

/-!
# Certified SysV x86-64 AIGER 1.9 Front-Door CEC Claims (`Claims.X64.CecFrontDoor19`)

Audit entrypoint for LeanQBE's closed `584`-fn SysV x86-64 AIGER 1.9 front-door equivalence
checker (`CecFrontDoor19`, `2168` B entry stack `≤ 4096` B across all `584` functions).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.CecFrontDoor19

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.CecFrontDoor19Cert
open LeanQbe.T.Examples.Cec LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.KissatLink (cecPlanLinkedMod)
open LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv
open LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge LeanQbe.T.Examples.Cec.Build.Amd64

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

/-- Latch reset compatibility checked by `fd19_check_resets` (`0/1` exact, free match). -/
theorem ResetCompat_def (g0 g1 : AigerSeq) (rm : RMap) :
    ResetCompat g0 g1 rm = ∀ j : Nat, j < g1.L → match rm.entries.getD j .free with
      | .goldBit idx inv => ∃ b : Bool, g1.latchReset.getD j .undef = LatchReset.ofBool b ∧
        g0.latchReset.getD idx .undef = LatchReset.ofBool (b ^^ inv)
      | .constVal v => g1.latchReset.getD j .undef = LatchReset.ofBool v
      | .free => True := rfl

/-- Unlinked `28`-fn AIGER 1.9 front-door module (sole extern `cec_check_bytes`). -/
theorem cecFd19PairModule_def :
    cecFd19PairModule = { fns := cecFd19PairFns, externs := cecFd19PairExterns, exits := [] } :=
  rfl

/-- Closed `584`-fn linked AIGER 1.9 front-door + CEC + Bitblast + Kissat module (`0` externs).
-/
theorem cecFd19LinkedMod_def :
    cecFd19LinkedMod = cecPlanLinkedMod.link cecFd19PairModule := rfl

end KeyDefinitions

/-- All `584` function signatures in `FrontDoor19Linked.cecFd19Mod` satisfy `x64LegalTarget`. -/
theorem cecFd19_x64_legalSigAll : LegalSigAll x64LegalTarget FrontDoor19Linked.cecFd19Mod.fns :=
  CecFrontDoor19Cert.cecFd19_x64_legalSigAll
/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_aiger19_pair"` in `cecFd19Cert`. -/
theorem cecFd19_x64_bound_le :
    FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair" ≤ 4096 :=
  CecFrontDoor19Cert.cecFd19_x64_bound_le
/-- Exact stack bound (`2168` B) for `"cec_check_aiger19_pair"` in `cecFd19Cert`. -/
theorem cecFd19_x64_bound_eq :
    FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair" = 2168 :=
  CecFrontDoor19Cert.cecFd19_x64_bound_eq
/-- Whole-module stack bound check (`≤ 4096` B across all `584` functions). -/
theorem cecFd19_x64_bounds_le :
    FrontDoor19Linked.cecFd19Cert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  CecFrontDoor19Cert.cecFd19_x64_bounds_le

/-- Kernel emission equality tying `FrontDoor19EmitData.{fns, hints}` to `cecFd19Cert`. -/
theorem cecFd19_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        FrontDoor19EmitData.fns FrontDoor19EmitData.hints =
      Except.ok (FrontDoor19Linked.cecFd19Cert.code, FrontDoor19Linked.cecFd19Cert.bounds) :=
  CecFrontDoor19Cert.cecFd19_x64_emit_eq

/-- Closed-module `.text` byte provenance for `FrontDoor19Linked.cecFd19Cert.code` on x86-64. -/
theorem cecFd19_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals FrontDoor19Linked.cecFd19Cert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc FrontDoor19Linked.cecFd19Cert.code none =
          .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc FrontDoor19Linked.cecFd19Cert.code baseAddr
      let exe := Kraken.Layout.apply layout FrontDoor19Linked.cecFd19Cert.code
      (∃ hsmall : exe.sizeBefore FrontDoor19Linked.cecFd19Cert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique
          (mkX64V2Host FrontDoor19Linked.cecFd19Cert.code layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        FrontDoor19Linked.cecFd19Cert.code layout blob :=
  CecFrontDoor19Cert.cecFd19_x64_obj_sound globals lm h hno baseAddr

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_aiger19_pair"` from `cecFd19Cert`. -/
theorem cecFd19_x64_fnSpec [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_aiger19_pair" ∧
      x64Target.FnSpec hh "cec_check_aiger19_pair"
        (cecFd19LinkedEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64])
        (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") 0 :=
  CecFrontDoor19Cert.cecFd19_x64_fnSpec k₀ hc hu

/-- Arbitrary-host SysV x86-64 machine soundness (`20#64 → TraceEquiv`, `10#64 → MiterNonEquiv`,
`0#64` reject). -/
theorem cecFd19_x64_sound_of_host [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr) (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st => x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 ∨ st.data.regs.get64 .rax = fdSat64 ∨
          st.data.regs.get64 .rax = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64
              (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
              (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair" + 8) ⋆ R)
            st.data.dmem) ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_x64_sound_of_host k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs rmapBs hintsBs workBs R hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmLen hHintsLen
    hWCapLen hmem

/-- SysV x86-64 accept soundness (`rax = 20#64 → TraceEquiv + ResetCompat`). -/
theorem cecFd19_x64_accept_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr) (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st => x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_x64_accept_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs rmapBs hintsBs workBs R hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmLen hHintsLen
    hWCapLen hmem

/-- Combinational (`L = 0`) SysV x86-64 accept soundness (`evalComb`). -/
theorem cecFd19_x64_comb_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr) (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st => x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdAccept64 →
          ∃ h0 h1, parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧ h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            (h0.base.L = 0 ∧ h1.base.L = 0 → ∀ iv, h0.base.evalComb iv = h1.base.evalComb iv)))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_x64_comb_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs hintsBs workBs R hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmZero hHintsLen hWCapLen
    hmem

/-- SysV x86-64 counterexample soundness (`rax = 10#64 → MiterNonEquiv`). -/
theorem cecFd19_x64_cex_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoor19Linked.cecFd19Cert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr) (hrsi : s.regs.get64 .rsi = hintsPtr)
    (hrdx : s.regs.get64 .rdx = hintsLen) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair"))
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st => x64Target.mach.pc st = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = fdSat64 →
          ∃ h0 h1 rm p,
            parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_x64_cex_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs rmapBs hintsBs workBs R hrdi hrsi hrdx hsp hDescNz hA0Len hA1Len hRmLen hHintsLen
    hWCapLen hmem

/-- Closed `x64Init` non-vacuity witness: `9`-field `0 0 0 0` accept (`20#64`). -/
theorem cecFd19_x64_nv_hdr9_run :
    Eventually (x64Target.mach.step FrontDoor19Linked.cecFd19Cert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = fdAccept64 ∧
        ∃ h0 h1 rm p,
          parseAiger19 hdr9GoldBs = some h0 ∧ parseAiger19 hdr9ImplBs = some h1 ∧
          h0.nFields = 9 ∧ h1.nFields = 9 ∧ h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap [] h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          MiterEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") hdr9NvCase.slabBytes
          (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr FrontDoor19Linked.cecFd19Cert.host
          "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_x64_nv_hdr9_run
/-- Closed `x64Init` non-vacuity witness: `B/J/F ≠ 0` seq accept (`20#64` + `TraceEquiv`). -/
theorem cecFd19_x64_nv_bjf_run :
    Eventually (x64Target.mach.step FrontDoor19Linked.cecFd19Cert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = fdAccept64 ∧
        ∃ h0 h1 rm p, ∃ (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
          parseAiger19 bjfGoldBs = some h0 ∧ parseAiger19 bjfImplBs = some h1 ∧
          h0.bad.size = 1 ∧ h0.justice.size = 1 ∧ h0.fair.size = 1 ∧
          h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
          ∃ hIn hOut, TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
            (h1.base.toSeqCircuit rm.piConsts)
            hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") bjfNvCase.slabBytes
          (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr FrontDoor19Linked.cecFd19Cert.host
          "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_x64_nv_bjf_run
/-- Closed `x64Init` non-vacuity witness: latch reset mismatch rejects (`0#64`). -/
theorem cecFd19_x64_nv_rst_run :
    Eventually (x64Target.mach.step FrontDoor19Linked.cecFd19Cert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = fdReject64 ∧
        ∃ h0 h1 rm,
          parseAiger19 rstGoldBs = some h0 ∧ parseAiger19 rstImplBs = some h1 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ¬ ResetCompat h0.base h1.base rm)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64])
          (FrontDoor19Linked.cecFd19Cert.bound "cec_check_aiger19_pair") rstNvCase.slabBytes
          (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ()))
        (x64Target.mach.labelAddr FrontDoor19Linked.cecFd19Cert.host
          "cec_check_aiger19_pair")) :=
  CecFrontDoor19Cert.cecFd19_x64_nv_rst_run
end

/-! ## Axiom Checks (`<= std3`) -/
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_x64_bound_eq
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_x64_obj_sound
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_x64_accept_sound
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_comb_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_x64_comb_sound
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_x64_cex_sound
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_nv_hdr9_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_x64_nv_hdr9_run
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_nv_bjf_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_x64_nv_bjf_run
/-- info: 'LeanQbe.Claims.X64.CecFrontDoor19.cecFd19_x64_nv_rst_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cecFd19_x64_nv_rst_run
end LeanQbe.Claims.X64.CecFrontDoor19
