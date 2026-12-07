/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AigerWitnessCert

/-!
# Certified SysV x86-64 HWMCC Safety-Witness Checker (`Claims.X64.AigerWitness`)

Self-contained audit entrypoint for LeanQBE's standalone `23`-fn SysV x86-64 HWMCC
safety-witness checker (`AigerWitness`, `0` externs, `0` exits, `192` B entry stack).

* `section KeyDefinitions`: restates `x64Target.Defined`, `x64Target.FnSpec`, `WitnessHits`,
  `Aiger19.BadReachableAt`, `witDescMem`, and `aigWitnessModule`.
* Stack, emit & ELF `.text` (`wit_x64_legalSigAll`, `wit_x64_bound_eq = 192`, `wit_x64_emit_eq`,
  `wit_x64_obj_sound`).
* Machine soundness (`wit_x64_fnSpec`, `wit_x64_sound_of_host`) & closed runs
  (`wit_x64_nv_valid_run`, `wit_x64_nv_reject_run`), `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.AigerWitness

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AigerWitnessCert
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full
open LeanQbe.T.Examples.Cec.WitnessLinkedBridge
open LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Amd64.Witness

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

/-- Witness `w` hits bad property `w.prop` on `g` at cycle `t` with reset/constraint safety. -/
theorem WitnessHits_def (g : Aiger19) (w : Witness19) (t : Nat) :
    WitnessHits g w t =
      (∃ hProp : w.prop < g.badLits.size,
        t < w.frames.size ∧ w.initCompat g ∧
        let (s0, tr) := w.trace g
        (∀ u ≤ t, ∀ c ∈ g.cons.toList,
          g.base.evalLit (tr u) (stateAt g.base.toSeqCircuit s0 tr u) c = true) ∧
        g.base.evalLit (tr t) (stateAt g.base.toSeqCircuit s0 tr t) g.badLits[w.prop] = true) :=
  rfl

/-- Trusted AIGER 1.9 safety reachability (`c U (c ∧ b)` at cycle `k` on property `i`). -/
theorem Aiger19_BadReachableAt_def (g : Aiger19) (i k : Nat) :
    g.BadReachableAt i k =
      (∃ (h : i < g.badLits.size) (s0 : Bits g.base.L) (tr : Nat → Bits g.base.I),
        (g.base.toSeqCircuit).initOk s0 ∧
        (∀ t ≤ k, ∀ c ∈ g.cons.toList,
          g.base.evalLit (tr t) (stateAt g.base.toSeqCircuit s0 tr t) c = true) ∧
        g.base.evalLit (tr k) (stateAt g.base.toSeqCircuit s0 tr k) g.badLits[i] = true) := rfl

/-- `48`-byte `WitDesc` descriptor footprint `witDescMem descPtr d`. -/
theorem witDescMem_def (descPtr : BitVec 64) (d : WitDescState) :
    witDescMem descPtr d = array64 descPtr d.u64s := rfl

/-- Closed standalone `23`-fn HWMCC safety-witness checker (`externs := []`, `exits := []`). -/
theorem aigWitnessModule_def :
    aigWitnessModule = { fns := aigWitnessFns, externs := [], exits := [] } := rfl

end KeyDefinitions

/-- All `23` signatures in `aigWitnessModule` satisfy `x64LegalTarget`. -/
theorem wit_x64_legalSigAll : LegalSigAll x64LegalTarget aigWitnessModule.fns :=
  AigerWitnessCert.wit_x64_legalSigAll

/-- Stack bound (`≤ 4096` B) for `"aig_check_witness"` in `witCert`. -/
theorem wit_x64_bound_le : witCert.bound "aig_check_witness" ≤ 4096 :=
  AigerWitnessCert.wit_x64_bound_le

/-- Exact stack bound (`192` B) for `"aig_check_witness"` in `witCert`. -/
theorem wit_x64_bound_eq : witCert.bound "aig_check_witness" = 192 :=
  AigerWitnessCert.wit_x64_bound_eq

/-- Whole-module stack bound check (`≤ 4096` B across all `23` functions). -/
theorem wit_x64_bounds_le : (witCert.bounds.all fun p => Nat.ble p.2 4096) = true :=
  AigerWitnessCert.wit_x64_bounds_le

/-- Kernel `compileModule` emission identity reproducing `witCert.code`. -/
theorem wit_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        aigWitnessModule.fns
        LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Witness.hints =
      Except.ok (witCert.code, witCert.bounds) :=
  AigerWitnessCert.wit_x64_emit_eq

/-- Closed-module `.text` byte provenance for `witCert.code` on SysV x86-64. -/
theorem wit_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals witCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc witCert.code none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc witCert.code baseAddr
      let exe := Kraken.Layout.apply layout witCert.code
      (∃ hsmall : exe.sizeBefore witCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host witCert.code layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        witCert.code layout blob :=
  AigerWitnessCert.wit_x64_obj_sound globals lm h hno baseAddr

/-- Arbitrary-host `Defined` + `FnSpec` for `"aig_check_witness"` from `witCert`. -/
theorem wit_x64_fnSpec [hh : _root_.Host] (k₀ : Nat)
    (hc : witCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique) :
    x64Target.Defined hh "aig_check_witness" ∧
      x64Target.FnSpec hh "aig_check_witness"
        (aigWitnessEnv "aig_check_witness" [i64] [i64])
        (witCert.bound "aig_check_witness") 0 :=
  AigerWitnessCert.wit_x64_fnSpec k₀ hc hu

/-- Arbitrary-host SysV x86-64 machine soundness (`10#64 → BadReachableAt`, `0#64` reject). -/
theorem wit_x64_sound_of_host [hh : _root_.Host] (k₀ : Nat)
    (hc : witCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr : BitVec 64) (d : WitDescState)
    (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = descPtr)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hAigLen : aigBs.length = d.aig_len.toNat)
    (hWitLen : witBs.length = d.wit_len.toNat) (hWorkLen : workBs.length = d.work_cap.toNat)
    (hm : (witFootprint descPtr d aigBs witBs workBs ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (witCert.bound "aig_check_witness"))
          (witCert.bound "aig_check_witness") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (x64Target.mach.step hh)
      (fun st =>
        x64Target.mach.pc st = ra ∧
        (∀ r : Reg64, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = wcSat64 ∨ st.data.regs.get64 .rax = wcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (witFootprint descPtr d aigBs witBs workBs' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (witCert.bound "aig_check_witness"))
              (witCert.bound "aig_check_witness" + 8) ⋆ R) st.data.dmem) ∧
        (st.data.regs.get64 .rax = wcSat64 →
          ∃ g w t, parseAiger19 aigBs = some g ∧
            parseWitness19 witBs g.base.I g.base.L = some w ∧
            t + 1 ≤ w.frames.size ∧ WitnessHits g w t ∧ g.BadReachableAt w.prop t))
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "aig_check_witness")) :=
  AigerWitnessCert.wit_x64_sound_of_host k₀ hc hu s ra descPtr d aigBs witBs workBs R
    hrdi hsp hDescNz hAigLen hWitLen hWorkLen hm

/-- Closed `x64Init` non-vacuity: valid 1-latch toggle witness returns `10#64`. -/
theorem wit_x64_nv_valid_run :
    Eventually (x64Target.mach.step witCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = wcSat64 ∧
        parseAiger19 toggleAigBs = some toggleAig19 ∧
        parseWitness19 toggleWitValidBs toggleAig19.base.I toggleAig19.base.L =
          some toggleWitValid ∧
        WitnessHits toggleAig19 toggleWitValid 1 ∧ toggleAig19.BadReachableAt 0 1)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64]) (witCert.bound "aig_check_witness")
          toggleValidNvCase.slabBytes (wcNvDescPtr, ()))
        (x64Target.mach.labelAddr witCert.host "aig_check_witness")) :=
  AigerWitnessCert.wit_x64_nv_valid_run

/-- Closed `x64Init` non-vacuity: 1-frame reject witness returns `0#64`. -/
theorem wit_x64_nv_reject_run :
    Eventually (x64Target.mach.step witCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧ st.data.regs.get64 .rax = wcReject64)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64]) (witCert.bound "aig_check_witness")
          toggleRejectNvCase.slabBytes (wcNvDescPtr, ()))
        (x64Target.mach.labelAddr witCert.host "aig_check_witness")) :=
  AigerWitnessCert.wit_x64_nv_reject_run

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.X64.AigerWitness.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerWitness.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.AigerWitness.wit_x64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerWitness.wit_x64_legalSigAll
/-- info: 'LeanQbe.Claims.X64.AigerWitness.wit_x64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerWitness.wit_x64_bound_eq
/-- info: 'LeanQbe.Claims.X64.AigerWitness.wit_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerWitness.wit_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.AigerWitness.wit_x64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerWitness.wit_x64_obj_sound
/-- info: 'LeanQbe.Claims.X64.AigerWitness.wit_x64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerWitness.wit_x64_fnSpec
/-- info: 'LeanQbe.Claims.X64.AigerWitness.wit_x64_sound_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerWitness.wit_x64_sound_of_host
/-- info: 'LeanQbe.Claims.X64.AigerWitness.wit_x64_nv_valid_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerWitness.wit_x64_nv_valid_run
/-- info: 'LeanQbe.Claims.X64.AigerWitness.wit_x64_nv_reject_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.AigerWitness.wit_x64_nv_reject_run

end LeanQbe.Claims.X64.AigerWitness
