/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.AigerWitnessCert

/-!
# Certified AAPCS64 Arm64 HWMCC Safety-Witness Checker (`Claims.Arm64.AigerWitness`)

Self-contained audit entrypoint for LeanQBE's standalone `23`-fn AAPCS64 Arm64 HWMCC
safety-witness checker (`AigerWitness`, `0` externs, `0` exits, `192` B entry stack).

* `section KeyDefinitions`: restates `armTarget.Defined`, `armTarget.FnSpec`, `WitnessHits`,
  `Aiger19.BadReachableAt`, `witDescMem`, and `aigWitnessModule`.
* Stack, emit & ELF `.text` (`wit_arm64_legalSigAll`, `wit_arm64_bound_eq = 192`,
  `wit_arm64_emit_eq`, `wit_arm64_obj_sound`).
* Machine soundness (`wit_arm64_fnSpec`, `wit_arm64_sound_of_host`) & closed runs
  (`wit_arm64_nv_valid_run`, `wit_arm64_nv_reject_run`), `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.AigerWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open Kraken.AArch64
open LeanQbe.T.Arm64.AigerWitnessCert
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full
open LeanQbe.T.Examples.Cec.WitnessLinkedBridge
open LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Arm64.Witness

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

/-- All `23` signatures in `aigWitnessModule` satisfy `armLegalTarget`. -/
theorem wit_arm64_legalSigAll : LegalSigAll armLegalTarget aigWitnessModule.fns :=
  AigerWitnessCert.wit_arm64_legalSigAll

/-- Stack bound (`≤ 4096` B) for `"aig_check_witness"` in `witCert`. -/
theorem wit_arm64_bound_le : witCert.bound "aig_check_witness" ≤ 4096 :=
  AigerWitnessCert.wit_arm64_bound_le

/-- Tight stack bound (`≤ 2048` B) for `"aig_check_witness"` in `witCert`. -/
theorem wit_arm64_bound_le_2048 : witCert.bound "aig_check_witness" ≤ 2048 :=
  AigerWitnessCert.wit_arm64_bound_le_2048

/-- Exact stack bound (`192` B) for `"aig_check_witness"` in `witCert`. -/
theorem wit_arm64_bound_eq : witCert.bound "aig_check_witness" = 192 :=
  AigerWitnessCert.wit_arm64_bound_eq

/-- Whole-module stack bound check (`≤ 4096` B across all `23` functions). -/
theorem wit_arm64_bounds_le : (witCert.bounds.all fun p => Nat.ble p.2 4096) = true :=
  AigerWitnessCert.wit_arm64_bounds_le

/-- Kernel `compileModule` emission identity reproducing `witCert.code`. -/
theorem wit_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        aigWitnessModule.fns
        LeanQbe.T.Examples.Cec.Build.Oracle.Arm64.Witness.hints =
      Except.ok (witCert.code, witCert.bounds) :=
  AigerWitnessCert.wit_arm64_emit_eq

/-- Closed-module `.text` byte provenance for `witCert.code` on AAPCS64 Arm64. -/
theorem wit_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals witCert.code false true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 witCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧ (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (AsmV2.lookupLabel lm.blob.labels) (AsmV2.lookupPoolAddr lm.blob)
        witCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  AigerWitnessCert.wit_arm64_obj_sound globals lm h hno

/-- Arbitrary-host `Defined` + `FnSpec` for `"aig_check_witness"` from `witCert`. -/
theorem wit_arm64_fnSpec [hh : _root_.Host] (k₀ : Nat)
    (hc : witCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique) :
    armTarget.Defined hh "aig_check_witness" ∧
      armTarget.FnSpec hh "aig_check_witness"
        (aigWitnessEnv "aig_check_witness" [i64] [i64])
        (witCert.bound "aig_check_witness") 0 :=
  AigerWitnessCert.wit_arm64_fnSpec k₀ hc hu

/-- Arbitrary-host AAPCS64 Arm64 machine soundness (`10#64 → BadReachableAt`, `0#64` reject). -/
theorem wit_arm64_sound_of_host [hh : _root_.Host] (k₀ : Nat)
    (hc : witCert.code.IsInfixAt _root_.Host.prog k₀) (hu : _root_.Host.LabelsUnique)
    (s : MachineData) (ra : Int64) (descPtr : BitVec 64) (d : WitDescState)
    (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hDescNz : descPtr ≠ 0#64) (hAigLen : aigBs.length = d.aig_len.toNat)
    (hWitLen : witBs.length = d.wit_len.toNat) (hWorkLen : workBs.length = d.work_cap.toNat)
    (hm : (witFootprint descPtr d aigBs witBs workBs ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (witCert.bound "aig_check_witness"))
        (witCert.bound "aig_check_witness") ⋆ R) s.dmem) :
    Eventually (armTarget.mach.step hh)
      (fun st =>
        armTarget.mach.pc st = ra ∧
        (∀ r : XReg, r ∈ [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = wcSat64 ∨
          (st.data.regs.getXReg .X0).toBitVec = wcReject64) ∧
        (∃ workBs', workBs'.length = d.work_cap.toNat ∧
          (witFootprint descPtr d aigBs witBs workBs' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (witCert.bound "aig_check_witness"))
              (witCert.bound "aig_check_witness") ⋆ R) st.data.dmem) ∧
        ((st.data.regs.getXReg .X0).toBitVec = wcSat64 →
          ∃ g w t, parseAiger19 aigBs = some g ∧
            parseWitness19 witBs g.base.I g.base.L = some w ∧
            t + 1 ≤ w.frames.size ∧ WitnessHits g w t ∧ g.BadReachableAt w.prop t))
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "aig_check_witness")) :=
  AigerWitnessCert.wit_arm64_sound_of_host k₀ hc hu s ra descPtr d aigBs witBs workBs R
    hx0 hsp hDescNz hAigLen hWitLen hWorkLen hm

/-- Closed `armInit` non-vacuity: valid 1-latch toggle witness returns `10#64`. -/
theorem wit_arm64_nv_valid_run :
    Eventually (armTarget.mach.step witCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = wcSat64 ∧
        parseAiger19 toggleAigBs = some toggleAig19 ∧
        parseWitness19 toggleWitValidBs toggleAig19.base.I toggleAig19.base.L =
          some toggleWitValid ∧
        WitnessHits toggleAig19 toggleWitValid 1 ∧ toggleAig19.BadReachableAt 0 1)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64]) (witCert.bound "aig_check_witness")
          toggleValidNvCase.slabBytes (wcNvDescPtr, ()))
        (armTarget.mach.labelAddr witCert.host "aig_check_witness")) :=
  AigerWitnessCert.wit_arm64_nv_valid_run

/-- Closed `armInit` non-vacuity: 1-frame reject witness returns `0#64`. -/
theorem wit_arm64_nv_reject_run :
    Eventually (armTarget.mach.step witCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = wcReject64)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64]) (witCert.bound "aig_check_witness")
          toggleRejectNvCase.slabBytes (wcNvDescPtr, ()))
        (armTarget.mach.labelAddr witCert.host "aig_check_witness")) :=
  AigerWitnessCert.wit_arm64_nv_reject_run

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.Arm64.AigerWitness.armTarget_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerWitness.armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_legalSigAll
/-- info: 'LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_bound_eq
/-- info: 'LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_obj_sound
/-- info: 'LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_sound_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_sound_of_host
/-- info: 'LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_nv_valid_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_nv_valid_run
/-- info: 'LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_nv_reject_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.AigerWitness.wit_arm64_nv_reject_run

end LeanQbe.Claims.Arm64.AigerWitness
