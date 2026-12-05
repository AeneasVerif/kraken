/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Witness.Proofs.Full
public import LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv

/-!
# Arch-Free HWMCC Safety-Witness Checker Claims (`Claims.Core.AigerWitness`)

Self-contained audit entrypoint for LeanQBE's standalone verified HWMCC safety-witness checker
(`Cec.Witness`, `23`-fn closed `aigWitnessModule`, `0` externs, `0` exits, zero Kissat/Kitten
dependencies):

* `section KeyDefinitions`: restates `parseWitness19`, `Witness19.groundInit`,
  `Witness19.groundTrace`, `WitnessHits`, `Aiger19.BadReachableAt`, `witDescMem`, and
  `aigWitnessModule`.
* Pure model bridge: `witnessHits_badReachable : WitnessHits g w t → g.BadReachableAt w.prop t`.
* Closed `ModuleOk`: `aigWitness_moduleOk`, `aigWitnessModule_wf`, `aigWitnessModule_fns_length`
  (`23` fns, `0` externs, `0` exits).
* End-to-end closed IR WP soundness (`aig_check_witness_sound`): returns `10#64 | 0#64`, preserves
  descriptor/AIGER/witness/frame memory, and `10#64` certifies valid `parseAiger19`,
  `parseWitness19`, `WitnessHits g w t`, and `g.BadReachableAt w.prop t`.
* Kernel-verified `NV-0` & `NV-1` witnesses: 1-latch toggle valid witness (`10#64`) and rejecting
  witness (`0#64`).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.AigerWitness

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Witness.Src.Check
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full
open LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv

public section

section KeyDefinitions

/-- Trusted HWMCC safety-witness parser:
`"1\n" "b" dec "\n" bit^L "\n" (bit^I "\n")+ "." ("\n")? <ignored-tail>`. -/
theorem parseWitness19_def (bs : List UInt8) (I L : Nat) :
    parseWitness19 bs I L =
      (do
        let p1 ← parseCh bs 0 49
        let p2 ← parseCh bs p1 10
        let p3 ← parseCh bs p2 98
        let (prop32, p4) ← parseDec bs p3
        let p5 ← parseCh bs p4 10
        let (init, p6) ← parseWitBitsLine bs L p5
        let frames ← parseWitnessFramesAux bs I p6 #[]
        some { prop := prop32.toNat, init := init, frames := frames }) := rfl

/-- Grounded initial latch state (`'x'` grounds to latch reset, or `false` if `.undef`). -/
theorem Witness19_groundInit_def (g : Aiger19) (w : Witness19) :
    w.groundInit g =
      fun j =>
        match w.init.getD j.val none with
        | some b => b
        | none =>
          match g.base.latchReset.getD j.val .undef with
          | .one => true
          | _ => false := rfl

/-- Grounded primary-input trace (`'x'` grounds to `false`). -/
theorem Witness19_groundTrace_def (g : Aiger19) (w : Witness19) :
    w.groundTrace g =
      fun t i =>
        match (w.frames.getD t #[]).getD i.val none with
        | some b => b
        | none => false := rfl

/-- Witness `w` hits bad property `w.prop` on model `g` at frame `t`, with reset-compatible
initial state and all constraints holding across cycles `0 .. t`. -/
theorem WitnessHits_def (g : Aiger19) (w : Witness19) (t : Nat) :
    WitnessHits g w t =
      (∃ hProp : w.prop < g.badLits.size,
        t < w.frames.size ∧
        w.initCompat g ∧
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

/-- Pure bridge: any hitting witness `w` at cycle `t` certifies `g.BadReachableAt w.prop t`. -/
theorem witnessHits_badReachable {g : Aiger19} {w : Witness19} {t : Nat}
    (h : WitnessHits g w t) : g.BadReachableAt w.prop t :=
  LeanQbe.T.Examples.Cec.Witness.Proofs.witnessHits_badReachable h

/-- Closed `ModuleOk` certificate for standalone `23`-fn `aigWitnessModule` (`0` externs). -/
theorem aigWitness_moduleOk : ModuleOk aigWitnessEnv aigWitnessModule :=
  LeanQbe.T.Examples.Cec.Witness.Proofs.Full.aigWitness_moduleOk

/-- Well-formedness of all `23` functions in `aigWitnessModule`. -/
theorem aigWitnessModule_wf : ∀ f ∈ aigWitnessModule.fns, f.Wf :=
  fun _ hf => aigWitness_moduleOk.wf_mem hf

/-- Exact function count of closed `aigWitnessModule` (`23` functions). -/
theorem aigWitnessModule_fns_length : aigWitnessModule.fns.length = 23 :=
  LeanQbe.T.Examples.Cec.Witness.Src.Module.aigWitnessModule_fns_length

/-- End-to-end closed IR WP soundness for `aig_check_witness` under
`Env.ofModule aigWitnessModule aigWitnessEnv`: returns `10#64 | 0#64`, preserves
descriptor/AIGER/witness/frame memory, and `10#64` certifies valid `parseAiger19`,
`parseWitness19`, `WitnessHits g w t`, and `g.BadReachableAt w.prop t`. -/
theorem aig_check_witness_sound
    (descPtr : BitVec 64) (d : WitDescState)
    (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hAigLen : aigBs.length = d.aig_len.toNat)
    (hWitLen : witBs.length = d.wit_len.toNat)
    (hWorkLen : workBs.length = d.work_cap.toNat)
    (hm : (witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆
      bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule aigWitnessModule aigWitnessEnv)
      aig_check_witness_body (descPtr, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = wcSat64 ∨ res = wcReject64) ∧
          (witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆
            bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = wcSat64 →
            ∃ (g : Aiger19) (w : Witness19) (t : Nat),
              parseAiger19 aigBs = some g ∧
              parseWitness19 witBs g.base.I g.base.L = some w ∧
              t + 1 ≤ w.frames.size ∧
              WitnessHits g w t ∧
              g.BadReachableAt w.prop t))
      (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Cec.Witness.Proofs.Full.aig_check_witness_sound
    descPtr d aigBs witBs workBs R m hDescNz hAigLen hWitLen hWorkLen hm

/-- Static `NV-0` witness: 1-latch toggle `toggleAig19` + `toggleWitValid` hits bad at `t = 1`. -/
theorem aig_witness_nv0_toggle_hits :
    parseAiger19 toggleAigBs = some toggleAig19 ∧
    parseWitness19 toggleWitValidBs toggleAig19.base.I toggleAig19.base.L =
      some toggleWitValid ∧
    WitnessHits toggleAig19 toggleWitValid 1 ∧
    toggleAig19.BadReachableAt 0 1 :=
  LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv.aig_witness_nv0_toggle_hits

/-- Kernel-verified `NV-1` witness: 1-latch toggle valid witness returning `10#64` (`wcSat64`). -/
theorem aig_witness_nv_valid :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigWitnessModule aigWitnessEnv)
        aig_check_witness_body (wcNvDescPtr, ()) toggleValidNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (wcSat64, ()) m' :=
  LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv.aig_witness_nv_valid

/-- Kernel-verified `NV-1` witness: 1-latch toggle rejecting witness returning `0#64`
(`wcReject64`). -/
theorem aig_witness_nv_reject :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigWitnessModule aigWitnessEnv)
        aig_check_witness_body (wcNvDescPtr, ()) toggleRejectNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (wcReject64, ()) m' :=
  LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv.aig_witness_nv_reject

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.Core.AigerWitness.parseWitness19_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.parseWitness19_def
/-- info: 'LeanQbe.Claims.Core.AigerWitness.witnessHits_badReachable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.witnessHits_badReachable
/-- info: 'LeanQbe.Claims.Core.AigerWitness.aigWitness_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.aigWitness_moduleOk
/-- info: 'LeanQbe.Claims.Core.AigerWitness.aig_check_witness_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.aig_check_witness_sound
/-- info: 'LeanQbe.Claims.Core.AigerWitness.aig_witness_nv_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.aig_witness_nv_valid
/-- info: 'LeanQbe.Claims.Core.AigerWitness.aig_witness_nv_reject' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.aig_witness_nv_reject

end LeanQbe.Claims.Core.AigerWitness
