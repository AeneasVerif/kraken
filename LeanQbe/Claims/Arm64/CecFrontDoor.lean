/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.CecFrontDoorCert

/-!
# Certified AAPCS64 Arm64 Front-Door AIGER Pair CEC Claims (`Claims.Arm64.CecFrontDoor`)

Self-contained audit entrypoint for LeanQBE's closed `576`-fn AAPCS64 Arm64 AIGER-pair
equivalence checker (`CecFrontDoor`):

* `section KeyDefinitions`: restates `armTarget.Defined`, `armTarget.FnSpec`, `TraceEquiv`,
  `AigerSeq.evalComb`, `MiterEquiv`, `MiterNonEquiv`, `bytesMem`, and `cecPairDescMem`.
* Stack & code emission guarantees (`cecFd_arm64_bound_eq = 1952` B `≤ 2048` B, `≤ 4096` B across
  all `576` functions, `cecFd_arm64_emit_eq`, `cecFd_arm64_obj_sound`).
* Machine soundness (`cecFd_arm64_sound_of_host`, `accept_sound`, `comb_sound`, `cex_sound`):
  returns `20 | 10 | 0`, `20#64 → TraceEquiv` under `(rm.toRegCorr g0.L g1.L hrm).Rel`,
  combinational `L = 0` corollary (`evalComb g0 iv = evalComb g1 iv`), `10#64 → MiterNonEquiv`.
* **Sequential scope**: sequential `TraceEquiv` is inductive 1-step-relation soundness under
  matching initial states; latch reset values (`latchReset`) are parsed by `parseAigerSeq` but
  not checked by `buildStepMiterOk`, and RMAP `piConsts` are part of the circuit spec
  (`toSeqCircuit rm.piConsts`). For `L > 0`, `10#64` witnesses 1-step miter non-equivalence.
* Closed `armInit` machine execution witnesses (`cecFd_arm64_nv_{comb,cex,seq}_run`).
* Enforces `<= std3` inline via `#guard_msgs in #print axioms` with `0` `LinkedCert`/`ModuleOk`
  hypotheses.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.CecFrontDoor

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.CecFrontDoorCert
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
open LeanQbe.T.Examples.Cec.Build.Arm64

public section

section KeyDefinitions

/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
theorem armTarget_Defined_def (h : _root_.Host) (l : Sym) :
    armTarget.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (armTarget.frame.label l) := Iff.rfl
/-- `armTarget.FnSpec h sym spec n nX`: AAPCS64 execution satisfies `spec` on `n`-byte frame. -/
theorem armTarget_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st =>
          (armTarget.mach.pc st = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            armTarget.RetsIn rets (armTarget.mach.data st) ∧
            armTarget.Restored s (armTarget.mach.data st) ∧
            (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧
              n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧
              armTarget.frameSpec.raReg (armTarget.mach.data st) ra' ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
                armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp)
                  ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl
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
          ∀ t : Nat, Bits.cast hOut (runTrace impl sI0 trI t).2 = (runTrace gold sG0 tr t).2 :=
  rfl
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

/-- All `576` function signatures in `FrontDoorLinked.cecFdMod` satisfy `armLegalTarget`. -/
theorem cecFd_arm64_legalSigAll : LegalSigAll armLegalTarget FrontDoorLinked.cecFdMod.fns :=
  CecFrontDoorCert.cecFd_arm64_legalSigAll
/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_arm64_bound_le : FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" ≤ 4096 :=
  CecFrontDoorCert.cecFd_arm64_bound_le
/-- Tight stack bound guarantee (`≤ 2048` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_arm64_bound_le_2048 :
    FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" ≤ 2048 :=
  CecFrontDoorCert.cecFd_arm64_bound_le_2048
/-- Exact stack bound (`1952` B) for `"cec_check_aiger_pair"` in `cecFdCert`. -/
theorem cecFd_arm64_bound_eq : FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair" = 1952 :=
  CecFrontDoorCert.cecFd_arm64_bound_eq
/-- Whole-module stack bound check (`≤ 4096` B across all `576` functions). -/
theorem cecFd_arm64_bounds_le :
    FrontDoorLinked.cecFdCert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  CecFrontDoorCert.cecFd_arm64_bounds_le

/-- Kernel-proven emission equality tying `FrontDoorEmitData.{fns, hints}` to
`FrontDoorLinked.cecFdCert`. -/
theorem cecFd_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        FrontDoorEmitData.fns FrontDoorEmitData.hints =
      Except.ok (FrontDoorLinked.cecFdCert.code, FrontDoorLinked.cecFdCert.bounds) :=
  CecFrontDoorCert.cecFd_arm64_emit_eq

/-- Closed-module (`loopAlign = false`, `relocs = []`) `.text` byte provenance for
`FrontDoorLinked.cecFdCert.code` on AAPCS64 Arm64. -/
theorem cecFd_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals FrontDoorLinked.cecFdCert.code false true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 FrontDoorLinked.cecFdCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧ (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (AsmV2.lookupLabel lm.blob.labels) (AsmV2.lookupPoolAddr lm.blob)
        FrontDoorLinked.cecFdCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  CecFrontDoorCert.cecFd_arm64_obj_sound globals lm h hno

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_aiger_pair"` from `cecFdCert`. -/
theorem cecFd_arm64_fnSpec [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_aiger_pair" ∧
      armTarget.FnSpec hh "cec_check_aiger_pair"
        (cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64])
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") 0 :=
  CecFrontDoorCert.cecFd_arm64_fnSpec k₀ hc hu

/-- Arbitrary-host AAPCS64 Arm64 machine soundness (`20#64 → TraceEquiv`, `10#64 → MiterNonEquiv`,
`0#64` reject). -/
theorem cecFd_arm64_sound_of_host [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr) (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆ fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (armTarget.mach.step hh)
      (fun st => armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∨
          (st.data.regs.getXReg .X0).toBitVec = fdSat64 ∨
          (st.data.regs.getXReg .X0).toBitVec = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (st.data.dmem =⋆ fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64
              (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
              (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧ ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_sound_of_host k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs rmapBs hintsBs workBs R hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen
    hWCapLen hmem
/-- AAPCS64 Arm64 accept soundness (`X0 = 20#64` → sequential `TraceEquiv`). -/
theorem cecFd_arm64_accept_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr) (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆ fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (armTarget.mach.step hh)
      (fun st => armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧ ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_accept_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs
    aig1Bs rmapBs hintsBs workBs R hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen
    hWCapLen hmem

/-- Combinational (`L = 0`, empty RMAP) AAPCS64 Arm64 accept soundness (`X0 = 20#64` →
`g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv, g0.evalComb iv = g1.evalComb iv`). -/
theorem cecFd_arm64_comb_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr) (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆ fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (armTarget.mach.step hh)
      (fun st => armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdAccept64 →
          ∃ g0 g1 : AigerSeq, parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            (g0.L = 0 ∧ g1.L = 0 → ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv)))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_comb_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs
    hintsBs workBs R hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmZero hHintsLen hWCapLen hmem

/-- AAPCS64 Arm64 counterexample soundness (`X0 = 10#64` → `MiterNonEquiv`). -/
theorem cecFd_arm64_cex_sound [hh : _root_.Host] (k₀ : Nat)
    (hc : FrontDoorLinked.cecFdCert.code.IsInfixAt _root_.Host.prog k₀)
    (hu : _root_.Host.LabelsUnique) (s : MachineData) (ra : Int64)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr) (hx1 : (s.regs.getXReg .X1).toBitVec = hintsPtr)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsLen)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (s.dmem =⋆ fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair"))
        (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (armTarget.mach.step hh)
      (fun st => armTarget.mach.pc st = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧ parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_cex_sound k₀ hc hu s ra descPtr hintsPtr hintsLen d aig0Bs aig1Bs
    rmapBs hintsBs workBs R hx0 hx1 hx2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem

/-- Closed `armInit` non-vacuity witness: combinational `L = 0` accept (`X0 = 20#64`). -/
theorem cecFd_arm64_nv_comb_run :
    Eventually (armTarget.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq combImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") combNvCase.slabBytes
          (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_nv_comb_run
/-- Closed `armInit` non-vacuity witness: combinational `L = 0` CEX (`X0 = 10#64`). -/
theorem cecFd_arm64_nv_cex_run :
    Eventually (armTarget.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdSat64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq neImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterNonEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") neNvCase.slabBytes
          (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_nv_cex_run
/-- Closed `armInit` non-vacuity witness: sequential `L = 1` accept (`X0 = 20#64`) with
explicit `RMAP1`. -/
theorem cecFd_arm64_nv_seq_run :
    Eventually (armTarget.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
          parseAigerSeq seqGoldBs = some g0 ∧ parseAigerSeq seqImplBs = some g1 ∧
          parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          g0.I = g1.I ∧ g0.O = g1.O ∧ ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
            TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") seqNvCase.slabBytes
          (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_nv_seq_run

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.armTarget_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_bound_eq
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_obj_sound
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_accept_sound
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_comb_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_comb_sound
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_cex_sound
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_nv_comb_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_nv_comb_run
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_nv_cex_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_nv_cex_run
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_nv_seq_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoor.cecFd_arm64_nv_seq_run

end LeanQbe.Claims.Arm64.CecFrontDoor
