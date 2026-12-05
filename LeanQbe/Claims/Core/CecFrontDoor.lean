/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Link
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Link
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

/-!
# Arch-Free Front-Door AIGER Pair CEC Claims (`Claims.Core.CecFrontDoor`)

Self-contained audit entrypoint for LeanQBE's verified combinational & sequential AIGER-pair
equivalence-checking front-door (`Cec.FrontDoor`), linked onto closed `cecPlanLinkedMod`
(`523` base fns -> `543`-fn closed `cecFrontDoorLinkedMod`, `0` externs, `0` exits):

* `section KeyDefinitions`: restates `TraceEquiv`, `AigerSeq.evalComb`, `MiterEquiv`,
  `MiterNonEquiv`, `bytesMem`, `cecPairDescMem`, `ModuleOk`, `Env.ofModule`,
  `cecFrontDoorPairModule`, and `cecFrontDoorLinkedMod`.
* Closed `ModuleOk`: `cecFdPair_moduleOk`, `cecFdLinked_moduleOk` (`543` fns), with zero `ModuleOk`
  hypotheses.
* End-to-end IR soundness (`cec_check_aiger_pair_linked_sound`, `cec_check_aiger_pair_comb_sound`):
  returns `20 | 10 | 0`, `20#64 → TraceEquiv` under `(rm.toRegCorr g0.L g1.L hrm).Rel`,
  combinational `L = 0` corollary (`evalComb g0 iv = evalComb g1 iv`), `10#64 → MiterNonEquiv`.
* **Sequential scope**: sequential `TraceEquiv` is inductive 1-step-relation soundness under
  matching initial states; latch reset values (`latchReset`) are parsed by `parseAigerSeq` but
  not checked by `buildStepMiterOk`, and RMAP `piConsts` are part of the circuit spec
  (`toSeqCircuit rm.piConsts`). For `L > 0`, `10#64` witnesses 1-step miter non-equivalence.
* Kernel-verified `NV-0` & `NV-1` witnesses across combinational `L = 0` accept (`20#64`),
  combinational `L = 0` CEX (`10#64`), and sequential `L = 1` accept (`20#64` with explicit
  `RMAP1`).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.CecFrontDoor

open Std.ExtHashMap Kraken LeanQbe.T
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv

public section

section KeyDefinitions

/-- Relational sequential trace equivalence parameterized by input/output widths and initial state
relation `R0`. -/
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
    g.evalComb iv =
      List.ofFn (fun j : Fin g.O =>
        g.evalLit (fun i => iv i.val) (Bits.zero g.L) (g.outs.getD j.val 0)) := rfl

/-- Combinational miter equivalence: every miter output literal pair evaluates identically under
all input assignments `ρ : Nat → Bool`. -/
theorem MiterEquiv_def (m : CecMiter) :
    MiterEquiv m = ∀ ρ q, q ∈ m.outs → m.orig.evalLit ρ q.1 = m.orig.evalLit ρ q.2 := rfl

/-- Combinational miter non-equivalence: some assignment `ρ` distinguishes an output pair. -/
theorem MiterNonEquiv_def (m : CecMiter) :
    MiterNonEquiv m = ∃ ρ q, q ∈ m.outs ∧ m.orig.evalLit ρ q.1 ≠ m.orig.evalLit ρ q.2 := rfl

/-- Byte-array separation footprint `bytesMem ptr bs` at base address `ptr`. -/
theorem bytesMem_def (ptr : BitVec 64) (bs : List UInt8) :
    bytesMem ptr bs = array (t := i8) ptr (bs.map UInt8.toBitVec) := rfl

/-- `64`-byte `CecPairDesc` descriptor footprint `cecPairDescMem descPtr d`. -/
theorem cecPairDescMem_def (descPtr : BitVec 64) (d : CecPairDescState) :
    cecPairDescMem descPtr d = array64 descPtr d.u64s := rfl

/-- Closed module soundness invariant: `nodup`, `wf_mem`, `wf_extern`, `acyclic`, and `fnsOk`. -/
theorem ModuleOk_def (Γ : Env) (M : Module) :
    ModuleOk Γ M ↔
      M.namesNodup ∧
      ∀ pre fn post, M.fns = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
          ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  ⟨fun h => ⟨h.nodup, h.fnsOk⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- `Env.ofModule M Γ`: exported module-restricted view of `Γ` accepting calls matching
`M.sigs`. -/
theorem Env_ofModule_def (M : Module) (Γ : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.ofModule M Γ f as bs xs m Q X ↔
      ((f, as, bs) ∈ M.sigs ∧ Γ f as bs xs m Q X) :=
  Iff.rfl

/-- Unlinked `20`-function AIGER-pair front-door module (sole extern `cec_check_bytes`). -/
theorem cecFrontDoorPairModule_def :
    cecFrontDoorPairModule =
      { fns := cecFrontDoorPairFns
        externs := [⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩]
        exits := [] } := rfl

/-- Closed `543`-fn linked front-door + CEC + Bitblast + plan-inlined Kissat module (`0`
externs, `0` exits). -/
theorem cecFrontDoorLinkedMod_def :
    cecFrontDoorLinkedMod = cecPlanLinkedMod.link cecFrontDoorPairModule := rfl

end KeyDefinitions

/-- Closed `ModuleOk` for `cecFrontDoorPairModule` (`20` fns, sole extern `cec_check_bytes`). -/
theorem cecFdPair_moduleOk : ModuleOk fdPairEnv cecFrontDoorPairModule :=
  cecFrontDoorPair_moduleOk

/-- Well-formedness of all `20` functions in `cecFrontDoorPairModule`. -/
theorem cecFdPairModule_wf : ∀ f ∈ cecFrontDoorPairModule.fns, f.Wf :=
  fun _ hf => cecFrontDoorPair_moduleOk.wf_mem hf

/-- Closed `ModuleOk` for linked `543`-fn `cecFrontDoorLinkedMod` (`0` externs, `0` exits). -/
theorem cecFdLinked_moduleOk : ModuleOk cecFrontDoorLinkedEnv cecFrontDoorLinkedMod :=
  cecFrontDoorLinked_moduleOk

/-- Exact function count of closed `cecFrontDoorLinkedMod` (`543` = `523` base + `20` front-door).
-/
theorem cecFdLinkedMod_fns_length : cecFrontDoorLinkedMod.fns.length = 543 :=
  cecFrontDoorLinkedMod_fns_length

/-- End-to-end closed IR WP soundness for `cec_check_aiger_pair` under
`Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv`:
returns `20 | 10 | 0`, `20#64 → TraceEquiv` under `rm.toRegCorr`, `10#64 → MiterNonEquiv`. -/
theorem cec_check_aiger_pair_linked_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
      bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
      cec_check_aiger_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              g0.I = g1.I ∧ g0.O = g1.O ∧
              ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
                TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Cec.FrontDoor.Link.cec_check_aiger_pair_linked_sound
    descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R m
    hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm

/-- Combinational (`L = 0`, empty RMAP) closed IR WP soundness for `cec_check_aiger_pair`:
`res = 20#64` (`fdAccept64`) implies `g0.I = g1.I ∧ g0.O = g1.O` and identical combinational
outputs `∀ iv, g0.evalComb iv = g1.evalComb iv`. -/
theorem cec_check_aiger_pair_comb_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
      bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr [] ⋆
      bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
      cec_check_aiger_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
            bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr [] ⋆
            bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ g0 g1 : AigerSeq,
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              g0.I = g1.I ∧ g0.O = g1.O ∧
              (g0.L = 0 ∧ g1.L = 0 →
                ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv)))
      (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Cec.FrontDoor.Link.cec_check_aiger_pair_comb_sound
    descPtr hintsPtr hintsLen d aig0Bs aig1Bs hintsBs workBs R m
    hDescNz hA0Len hA1Len hRmZero hHintsLen hWCapLen hm

/-- Static `NV-0` combinational `L = 0` equivalence witness (`combGoldBs`, `combImplBs`). -/
theorem cec_fd_nv0_comb_equiv :
    ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
      parseAigerSeq combGoldBs = some g0 ∧
      parseAigerSeq combImplBs = some g1 ∧
      parseRMap [] g0.I g0.L g1.L = some rm ∧
      buildStepMiterProb g0 g1 rm = some p ∧
      MiterEquiv p.toMiter :=
  fd_nv_comb_equiv

/-- Static `NV-0` combinational `L = 0` non-equivalence witness (`combGoldBs`, `neImplBs`). -/
theorem cec_fd_nv0_comb_nonequiv :
    ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
      parseAigerSeq combGoldBs = some g0 ∧
      parseAigerSeq neImplBs = some g1 ∧
      parseRMap [] g0.I g0.L g1.L = some rm ∧
      buildStepMiterProb g0 g1 rm = some p ∧
      MiterNonEquiv p.toMiter :=
  fd_nv_comb_nonequiv

/-- Static `NV-0` sequential `L = 1` equivalence witness (`seqGoldBs`, `seqImplBs`,
`seqRmapBs`). -/
theorem cec_fd_nv0_seq_equiv :
    ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
      parseAigerSeq seqGoldBs = some g0 ∧
      parseAigerSeq seqImplBs = some g1 ∧
      parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧
      buildStepMiterProb g0 g1 rm = some p ∧
      MiterEquiv p.toMiter :=
  fd_nv_seq_equiv

/-- Kernel-verified `NV-1` witness: combinational `L = 0` accept returning `20#64`. -/
theorem cec_fd_comb_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
        cec_check_aiger_pair_body
        (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ())
        combNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv.cec_fd_comb_accept_nv

/-- Kernel-verified `NV-1` witness: combinational `L = 0` CEX returning `10#64`. -/
theorem cec_fd_comb_cex_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
        cec_check_aiger_pair_body
        (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ())
        neNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (fdSat64, ()) m' :=
  LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv.cec_fd_comb_cex_nv

/-- Kernel-verified `NV-1` witness: sequential `L = 1` accept returning `20#64`. -/
theorem cec_fd_seq_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecFrontDoorLinkedMod cecFrontDoorLinkedEnv)
        cec_check_aiger_pair_body
        (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ())
        seqNvCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv.cec_fd_seq_accept_nv

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.TraceEquiv_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.TraceEquiv_def
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cecFdLinked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cecFdLinked_moduleOk
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cec_check_aiger_pair_linked_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cec_check_aiger_pair_linked_sound
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cec_check_aiger_pair_comb_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cec_check_aiger_pair_comb_sound
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cec_fd_nv0_comb_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cec_fd_nv0_comb_equiv
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cec_fd_nv0_seq_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cec_fd_nv0_seq_equiv
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cec_fd_comb_accept_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cec_fd_comb_accept_nv
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cec_fd_comb_cex_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cec_fd_comb_cex_nv
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cec_fd_seq_accept_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cec_fd_seq_accept_nv

section Aiger19
open Examples.Cec.FrontDoor19.Src.CheckReset Examples.Cec.FrontDoor19.Src.Module
open Examples.Cec.FrontDoor19.Link Examples.Cec.FrontDoor19.Proofs.FullNv
public section
theorem ResetCompat_def (g0 g1 : AigerSeq) (rm : RMap) :
    ResetCompat g0 g1 rm = ∀ j : Nat, j < g1.L → match rm.entries.getD j .free with
      | .goldBit idx inv => ∃ b : Bool, g1.latchReset.getD j .undef = LatchReset.ofBool b ∧
        g0.latchReset.getD idx .undef = LatchReset.ofBool (b ^^ inv)
      | .constVal v => g1.latchReset.getD j .undef = LatchReset.ofBool v
      | .free => True := rfl
theorem cecFd19Pair_moduleOk :
    ModuleOk Examples.Cec.FrontDoor19.Proofs.Full.fd19PairEnv cecFd19PairModule :=
  Examples.Cec.FrontDoor19.Proofs.Full.cecFd19Pair_moduleOk
theorem cecFd19Linked_moduleOk : ModuleOk cecFd19LinkedEnv cecFd19LinkedMod :=
  Examples.Cec.FrontDoor19.Link.cecFd19Linked_moduleOk
theorem cecFd19LinkedMod_fns_length : cecFd19LinkedMod.fns.length = 551 :=
  Examples.Cec.FrontDoor19.Link.cecFd19LinkedMod_fns_length
theorem cec_check_aiger19_pair_linked_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hNz : descPtr ≠ 0#64) (hA0 : aig0Bs.length = d.aig0_len.toNat)
    (hA1 : aig1Bs.length = d.aig1_len.toNat) (hRm : rmapBs.length = d.rmap_len.toNat)
    (hH : hintsBs.length = hintsLen.toNat) (hW : workBs.length = d.work_cap.toNat)
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
      bytesMem d.rmap_ptr rmapBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
      cec_check_aiger19_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' => ∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
        (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
          bytesMem d.rmap_ptr rmapBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs' ⋆ R) m' ∧
        (res = fdAccept64 → ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
          (hrm : rm.Wf h0.base.I h0.base.L h1.base.L), parseAiger19 aig0Bs = some h0 ∧
          parseAiger19 aig1Bs = some h1 ∧ h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
          ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
          TraceEquiv (h0.base.toSeqCircuit rm.piConsts) (h1.base.toSeqCircuit rm.piConsts)
            hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
        (res = fdSat64 → ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
          parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧ h0.cons.size = 0 ∧
          h1.cons.size = 0 ∧ parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          MiterNonEquiv p.toMiter)) (fun _ _ _ _ => False) :=
  Examples.Cec.FrontDoor19.Link.cec_check_aiger19_pair_linked_sound descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R m hNz hA0 hA1 hRm hH hW hm
theorem cec_fd19_hdr9_accept_nv : ∀ Q : Post [i64],
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv) cec_check_aiger19_pair_body
      (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ())
      hdr9NvCase.mem Q (fun _ _ _ _ => False) → ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  Examples.Cec.FrontDoor19.Proofs.FullNv.cec_fd19_hdr9_accept_nv
theorem cec_fd19_bjf_accept_nv : ∀ Q : Post [i64],
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv) cec_check_aiger19_pair_body
      (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ())
      bjfNvCase.mem Q (fun _ _ _ _ => False) → ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  Examples.Cec.FrontDoor19.Proofs.FullNv.cec_fd19_bjf_accept_nv
theorem cec_fd19_rst_mismatch_reject_nv : ∀ Q : Post [i64],
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv) cec_check_aiger19_pair_body
      (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ())
      rstNvCase.mem Q (fun _ _ _ _ => False) → ∃ m' : Mem 64, Q (fdReject64, ()) m' :=
  Examples.Cec.FrontDoor19.Proofs.FullNv.cec_fd19_rst_mismatch_reject_nv
end
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cecFd19Linked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cecFd19Linked_moduleOk
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor.cec_check_aiger19_pair_linked_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor.cec_check_aiger19_pair_linked_sound
end Aiger19
end LeanQbe.Claims.Core.CecFrontDoor
