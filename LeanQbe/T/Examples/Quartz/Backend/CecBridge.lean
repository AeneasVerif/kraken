/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.ArtSound
public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.BvAigOps
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Netlist.Cells
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Cec.Netlist.Lower
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.BitblastLemmas
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode

/-!
# Verified CEC, `Cec.Netlist`, `CecFrontDoor`/`19` & `Arisca` Theorem Bridge
  (`Quartz.Backend.CecBridge`)

Pure `<= std3` (`0` Kissat / C0-proof / arch imports, `0` custom axioms) theorem combinators
connecting `WordModule.step` / `WordModule.evalComb` / `WordModule.runTrace` directly to:
1. **Zero-Axiom Kernel FRAIG (`Cec.BvFraigVerify.verifyCecFraig`):** combinational and
   sequential `TraceEquiv` between `WordModule`s, `AigerSeq`s, and lowered structural netlists.
2. **Pure-Lean Structural Gate-Level Netlists (`Cec.Netlist.lower_step_sound` &
   `lowerElabToAig_sound`):** relating directly parsed structural standard-cell & DFF netlists
   (zero external synthesis tools in TCB!) directly to `WordModule.step` and `WordModule.runTrace`.
3. **`CEC2` / `CecFrontDoor` / `CecFrontDoor19` (`AigerSeq` / `Aiger19` / `RMAP1` /
   `ResetCompat`):** symbolic gold-AIGER and `RMAP1` parser elimination yielding `TraceEquiv`
   (including `traceEquiv_from_reset`) from verified native checker postconditions.
4. **`Arisca` (`SPEC_MITER` & Unsigned Multiplier):** `buildAriscaMiterAiger` + symbolic
   `arisca_parseAig_encodeAigerSeq` bridging `ariscaCircuitProp 2#32` and `0#32` to `WordModule`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

@[expose] public section

/-! ## 1. Miter Builders, Fast Helpers & Structural Netlist Wrappers -/

/-- Shift internal gate literals (`node > nPi`) by `+ shift`, keeping `0` and atoms `1..nPi`. -/
def shiftLit (nPi shift : Nat) (l : UInt32) : UInt32 :=
  if (l >>> 1).toNat ≤ nPi then l
  else UInt32.ofNat (2 * ((l >>> 1).toNat + shift) + (l &&& 1).toNat)

/-- Merge two AIGs sharing `g0.A` atoms (`g0` gates followed by shifted `g1` gates). -/
def mergeMiterAig (g0 g1 : Aig) : Aig where
  A := g0.A
  nodes := g0.nodes ++ g1.nodes.map fun gate =>
    (shiftLit g0.A g0.nodes.size gate.1, shiftLit g0.A g0.nodes.size gate.2)

/-- Build a `CecProb` pairing `outs0` of `g0` against `outs1` of `g1`. -/
def mergeMiterProb (g0 : Aig) (outs0 : List UInt32) (g1 : Aig) (outs1 : List UInt32) : CecProb where
  orig := mergeMiterAig g0 g1
  outs := outs0.zip (outs1.map (shiftLit g0.A g0.nodes.size))

/-- List-based `O(N)` kernel-fast mirror of `mergeMiterProb` (avoids `Array.append`/`Array.map`). -/
def fastMergeMiterProb (g0 : Aig) (outs0 : List UInt32) (g1 : Aig) (outs1 : List UInt32) :
    CecProb where
  orig := {
    A := g0.A
    nodes := (g0.nodes.toList ++ g1.nodes.toList.map fun gate =>
      (shiftLit g0.A g0.nodes.size gate.1, shiftLit g0.A g0.nodes.size gate.2)).toArray
  }
  outs := outs0.zip (outs1.map (shiftLit g0.A g0.nodes.size))

/-- List-based `O(N)` kernel-fast mirror of `buildStepMiterProb`. -/
def fastBuildStepMiterProb (g0 g1 : AigerSeq) (rm : RMap) : Option CecProb :=
  if buildStepMiterOk g0 g1 rm then
    let nPiM := g0.I + g0.L + rm.nFree
    let gates0 := g0.ands.toList.map fun (r1, r0) =>
      (remapGoldLit g0.I g0.L nPiM rm.piConsts r1,
       remapGoldLit g0.I g0.L nPiM rm.piConsts r0)
    let gates1 := g1.ands.toList.map fun (r1, r0) =>
      (remapImplLit g0.I g0.L g0.A nPiM rm r1,
       remapImplLit g0.I g0.L g0.A nPiM rm r0)
    some { orig := { A := nPiM, nodes := (gates0 ++ gates1).toArray }
         , outs := buildStepMiterOuts g0 g1 rm }
  else
    none

/-- Structurally recursive topological well-formedness check on gate lists. -/
def checkAigWfList (nPi idx : Nat) : List (UInt32 × UInt32) → Bool
  | [] => true
  | gate :: rest =>
    let lim := nPi + 1 + idx
    decide ((gate.1 >>> 1).toNat < lim) && decide ((gate.2 >>> 1).toNat < lim) &&
      checkAigWfList nPi (idx + 1) rest

/-- Decidable well-formedness check for an `Aig`. -/
def checkAigWf (g : Aig) : Bool :=
  checkAigWfList g.A 0 g.nodes.toList

/-- Decidable well-formedness & bounds check for `mergeMiterProb g0 outs0 g1 outs1`. -/
def checkMergePairWf (g0 : Aig) (outs0 : List UInt32) (g1 : Aig) (outs1 : List UInt32) : Bool :=
  checkAigWf g0 && checkAigWf g1 &&
  (g0.A == g1.A) &&
  decide (g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes) &&
  decide (1 ≤ outs0.length) && decide (outs0.length ≤ cecMaxOut) &&
  (outs0.length == outs1.length) &&
  outs0.all (fun l => decide ((l >>> 1).toNat < g0.A + 1 + g0.nodes.size)) &&
  outs1.all (fun l => decide ((l >>> 1).toNat < g1.A + 1 + g1.nodes.size))

/-- Bit-vector combinational evaluation of an `AigerSeq` (`L = 0` or zero-initialized latches). -/
def evalCombBits (g : AigerSeq) (inp : Bits g.I) : Bits g.O :=
  fun j => g.evalLit inp (Bits.zero g.L) (g.outs.getD j.val 0)

/-- `SeqCircuit` induced by an elaborated structural netlist `nl` and `(aig, nextLits, outLits)`. -/
def mkElabSeqCircuit (nl : ElabNetlist) (aig : Aig)
    (nextLits outLits : Array UInt32) : SeqCircuit where
  nIn := nl.piIds.size
  nOut := nl.poSigs.size
  nReg := nl.flops.size
  nextState := fun inp st i => aig.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0)
  outFn := fun inp st j => aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0)
  blackboxes := nl.blackboxes

/-- Build a `2 * g0.O`-output combinational `AigerSeq` miter suitable for `Arisca` `SPEC_MITER`
(`spec = 2#32`), preserving canonical sorted gate operands (`r1 ≤ r0`). -/
def buildAriscaMiterAiger (g0 g1 : AigerSeq) : Option AigerSeq :=
  if g0.I == g1.I && g0.L == 0 && g1.L == 0 && g0.O == g1.O &&
      decide (g0.I + g0.A + g1.A ≤ aigerMaxM) then
    let shifted1 := g1.ands.map fun (r1, r0) =>
      let s1 := shiftLit g0.I g0.A r1
      let s0 := shiftLit g0.I g0.A r0
      if s1 > s0 then (s0, s1) else (s1, s0)
    some {
      I := g0.I
      L := 0
      O := g0.O + g1.O
      A := g0.A + g1.A
      latchNext := #[]
      latchReset := #[]
      outs := g0.outs ++ g1.outs.map (shiftLit g0.I g0.A)
      ands := g0.ands ++ shifted1
    }
  else
    none

/-- Extract value from `Option α` witnessed by `o.isSome = true`. -/
def optGet {α : Type} : (o : Option α) → o.isSome = true → α
  | some a, _ => a

/-- Force WHNF evaluation of `n : Nat` before passing to `k` during kernel reduction. -/
def forceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match Nat.add n 0 with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

/-- Direct list recursion shifting gate literal pairs `(g1, g2)` by `(a0, n0)`. -/
def fastShiftGates (a0 n0 : Nat) : List (UInt32 × UInt32) → List (UInt32 × UInt32)
  | [] => []
  | (g1, g2) :: gs => (shiftLit a0 n0 g1, shiftLit a0 n0 g2) :: fastShiftGates a0 n0 gs

/-- Direct list recursion checking `(l >>> 1).toNat < lim` over output literals. -/
def fastCheckOutsBound (lim : Nat) : List UInt32 → Bool
  | [] => true
  | l :: ls => decide ((l >>> 1).toNat < lim) && fastCheckOutsBound lim ls

/-- Kernel-fast `forceNat`-strict mirror of `checkMergePairWf`. -/
def fastCheckMergePairWf (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : Bool :=
  forceNat g0.A fun a0 =>
  forceNat g1.A fun a1 =>
  let l0 := g0.nodes.toList
  let l1 := g1.nodes.toList
  forceNat l0.length fun n0 =>
  forceNat l1.length fun n1 =>
  forceNat outs0.length fun lo0 =>
  forceNat outs1.length fun lo1 =>
    checkAigWfList a0 0 l0 && checkAigWfList a1 0 l1 &&
    (a0 == a1) &&
    decide (a0 + 1 + n0 + n1 < cecMaxNodes) &&
    decide (1 ≤ lo0) && decide (lo0 ≤ cecMaxOut) &&
    (lo0 == lo1) &&
    fastCheckOutsBound (a0 + 1 + n0) outs0 &&
    fastCheckOutsBound (a1 + 1 + n1) outs1

/-- Kernel-fast `forceNat`-strict mirror of `mergeMiterProb`. -/
def fastMergeMiter (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : CecProb :=
  forceNat g0.A fun a0 =>
  let l0 := g0.nodes.toList
  let l1 := g1.nodes.toList
  forceNat l0.length fun n0 =>
    { orig := { A := a0, nodes := ⟨l0 ++ fastShiftGates a0 n0 l1⟩ }
    , outs := outs0.zip (outs1.map (shiftLit a0 n0)) }

/-- Kernel-fast combinational FRAIG CEC runner over compiled gold `Option AigerSeq` and
lowered netlist `Except String (Aig × Array UInt32 × Array UInt32)`. -/
def runCombCec (optGold : Option AigerSeq)
    (resLow : Except String (Aig × Array UInt32 × Array UInt32))
    (lim : Nat) (steps : List FraigStep) : Bool :=
  match optGold, resLow with
  | some gold, .ok (aig, _, outs) =>
    fastCheckMergePairWf gold.toAig gold.outs.toList aig outs.toList &&
    verifyCecFraig lim (fastMergeMiter gold.toAig gold.outs.toList aig outs.toList) steps
  | _, _ => false

/-- Kernel-fast single-step sequential FRAIG CEC runner over compiled gold `Option AigerSeq` and
lowered netlist `Except String (Aig × Array UInt32 × Array UInt32)`. -/
def runSeqCec (optGold : Option AigerSeq)
    (resLow : Except String (Aig × Array UInt32 × Array UInt32))
    (poSz flSz lim : Nat) (steps : List FraigStep) : Bool :=
  match optGold, resLow with
  | some gold, .ok (aig, nx, outs) =>
    let o0 := gold.outs.toList ++ gold.latchNext.toList
    let o1 := outs.toList ++ nx.toList
    ((outs.size == poSz) && (nx.size == flSz)) &&
    fastCheckMergePairWf gold.toAig o0 aig o1 &&
    verifyCecFraig lim (fastMergeMiter gold.toAig o0 aig o1) steps
  | _, _ => false

/-- Kernel-fast inductive-invariant FRAIG CEC runner over compiled `Option Aiger19`,
decidable latch-bound checker `chkWf`, and miter builder `mkProb`. -/
def runIndInvCec {α : Type} (optG19 : Option Aiger19)
    (chkWf : Nat → α → Bool) (mkProb : Aiger19 → α → Option CecProb) (inv : α)
    (lim : Nat) (steps : List FraigStep) : Bool :=
  match optG19 with
  | none => false
  | some g19 =>
    chkWf g19.base.L inv &&
    match mkProb g19 inv with
    | none => false
    | some p => verifyCecFraig lim p steps

/-- Ascending contiguous `Nat` list `[cur, cur + 1, ..., cur + k - 1]`. -/
def gRangeGo (cur : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => cur :: gRangeGo (cur + 1) k

-- Compact `FraigStep` witness builders (`open FraigDSL`).
namespace FraigDSL

def z (n : Nat) : List Nat := List.replicate n 0
def r (lo hi : Nat) : List Nat := if lo ≤ hi then gRangeGo lo (hi - lo + 1) else []
def fsS (c : Nat) (hs : List Nat) : FraigStep := .strash c hs
def fsE (t ref : Nat) (cs : List Nat) : FraigStep := .equivSat t (UInt32.ofNat ref) cs
def fsO (cs : List Nat) : FraigStep := .outputSat cs

end FraigDSL

end

public section

/-! ## 2. Miter Soundness & `Cec.Netlist` Atom-Env Agreement -/

theorem fastMergeMiterProb_eq (g0 : Aig) (outs0 : List UInt32) (g1 : Aig) (outs1 : List UInt32) :
    fastMergeMiterProb g0 outs0 g1 outs1 = mergeMiterProb g0 outs0 g1 outs1 := by
  unfold fastMergeMiterProb mergeMiterProb mergeMiterAig
  congr 1; congr 1
  apply Array.toList_inj.mp
  simp [Array.toList_append, Array.toList_map]

theorem fastBuildStepMiterProb_eq (g0 g1 : AigerSeq) (rm : RMap) :
    fastBuildStepMiterProb g0 g1 rm = buildStepMiterProb g0 g1 rm := by
  unfold fastBuildStepMiterProb buildStepMiterProb
  split
  · dsimp only
    congr 1; congr 1; congr 1
    apply Array.toList_inj.mp
    simp [Array.toList_append, Array.toList_map]
  · rfl

theorem optGet_eq {α : Type} :
    ∀ (o : Option α) (h : o.isSome = true), o = some (optGet o h)
  | some _, _ => rfl

theorem forceNat_eq {β : Type} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  cases n <;> rfl

theorem fastShiftGates_eq (a0 n0 : Nat) (gs : List (UInt32 × UInt32)) :
    fastShiftGates a0 n0 gs =
      gs.map fun gate => (shiftLit a0 n0 gate.1, shiftLit a0 n0 gate.2) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g; simp only [fastShiftGates, List.map_cons, ih]

theorem fastCheckOutsBound_eq (lim : Nat) (os : List UInt32) :
    fastCheckOutsBound lim os = os.all (fun l => decide ((l >>> 1).toNat < lim)) := by
  induction os with
  | nil => rfl
  | cons l ls ih => simp only [fastCheckOutsBound, List.all_cons, ih]

theorem fastCheckMergePairWf_eq (g0 : Aig) (o0 : List UInt32)
    (g1 : Aig) (o1 : List UInt32) :
    fastCheckMergePairWf g0 o0 g1 o1 = checkMergePairWf g0 o0 g1 o1 := by
  unfold fastCheckMergePairWf
  rw [forceNat_eq, forceNat_eq]
  dsimp only
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq]
  simp only [fastCheckOutsBound_eq, checkMergePairWf, checkAigWf, Array.size]

theorem fastMergeMiter_eq {a0 : Aig} {o0 : List UInt32} {a1 : Aig} {o1 : List UInt32}
    {lim : Nat} {steps : List FraigStep}
    (h : verifyCecFraig lim (fastMergeMiter a0 o0 a1 o1) steps = true) :
    verifyCecFraig lim (mergeMiterProb a0 o0 a1 o1) steps = true := by
  suffices fastMergeMiter a0 o0 a1 o1 = mergeMiterProb a0 o0 a1 o1 by rwa [← this]
  rw [← fastMergeMiterProb_eq]
  unfold fastMergeMiter
  rw [forceNat_eq]
  dsimp only
  rw [forceNat_eq, fastShiftGates_eq]
  rfl

theorem runCombCec_sound {optGold : Option AigerSeq}
    {resLow : Except String (Aig × Array UInt32 × Array UInt32)}
    {lim : Nat} {steps : List FraigStep}
    (h : runCombCec optGold resLow lim steps = true) :
    ∃ (gold : AigerSeq) (aig : Aig) (nx outs : Array UInt32),
      optGold = some gold ∧ resLow = .ok (aig, nx, outs) ∧
      checkMergePairWf gold.toAig gold.outs.toList aig outs.toList = true ∧
      verifyCecFraig lim (mergeMiterProb gold.toAig gold.outs.toList aig outs.toList) steps =
        true := by
  unfold runCombCec at h
  cases optGold with
  | none => simp at h
  | some gold =>
    cases resLow with
    | error _ => simp at h
    | ok lowT =>
      rcases lowT with ⟨aig, nx, outs⟩
      simp only [Bool.and_eq_true] at h
      exact ⟨gold, aig, nx, outs, rfl, rfl, fastCheckMergePairWf_eq _ _ _ _ ▸ h.1,
        fastMergeMiter_eq h.2⟩

theorem runSeqCec_sound {optGold : Option AigerSeq}
    {resLow : Except String (Aig × Array UInt32 × Array UInt32)}
    {poSz flSz lim : Nat} {steps : List FraigStep}
    (h : runSeqCec optGold resLow poSz flSz lim steps = true) :
    ∃ (gold : AigerSeq) (aig : Aig) (nx outs : Array UInt32),
      optGold = some gold ∧ resLow = .ok (aig, nx, outs) ∧
      outs.size = poSz ∧ nx.size = flSz ∧
      checkMergePairWf gold.toAig (gold.outs.toList ++ gold.latchNext.toList)
        aig (outs.toList ++ nx.toList) = true ∧
      verifyCecFraig lim (mergeMiterProb gold.toAig (gold.outs.toList ++ gold.latchNext.toList)
        aig (outs.toList ++ nx.toList)) steps = true := by
  unfold runSeqCec at h
  cases optGold with
  | none => simp at h
  | some gold =>
    cases resLow with
    | error _ => simp at h
    | ok lowT =>
      rcases lowT with ⟨aig, nx, outs⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨hOutSz, hNxSz⟩, hchk⟩, hver⟩
      exact ⟨gold, aig, nx, outs, rfl, rfl, hOutSz, hNxSz,
        fastCheckMergePairWf_eq _ _ _ _ ▸ hchk, fastMergeMiter_eq hver⟩

theorem runIndInvCec_sound {α : Type} {optG19 : Option Aiger19}
    {chkWf : Nat → α → Bool} {mkProb : Aiger19 → α → Option CecProb} {inv : α}
    {lim : Nat} {steps : List FraigStep}
    (h : runIndInvCec optG19 chkWf mkProb inv lim steps = true) :
    ∃ (g19 : Aiger19) (p : CecProb),
      optG19 = some g19 ∧
      chkWf g19.base.L inv = true ∧
      mkProb g19 inv = some p ∧
      verifyCecFraig lim p steps = true := by
  unfold runIndInvCec at h
  cases optG19 with
  | none => simp at h
  | some g19 =>
    cases hp : mkProb g19 inv with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Bool.and_eq_true] at h
      exact ⟨g19, p, rfl, h.1, hp, h.2⟩

private theorem checkAigWfList_sound (nPi : Nat) :
    ∀ (idx : Nat) (gs : List (UInt32 × UInt32)),
      checkAigWfList nPi idx gs = true →
      ∀ k (hk : k < gs.length),
        (gs[k].1 >>> 1).toNat < nPi + 1 + (idx + k) ∧
        (gs[k].2 >>> 1).toNat < nPi + 1 + (idx + k)
  | _, [], _, _, hk => nomatch hk
  | _, _ :: _, h, 0, _ => by
    simp only [checkAigWfList, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | idx, _ :: rest, h, k + 1, hk => by
    simp only [checkAigWfList, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrec := checkAigWfList_sound nPi (idx + 1) rest h.2 k (Nat.lt_of_succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec

theorem aigWf_of_checkAigWf {g : Aig} (h : checkAigWf g = true) : g.Wf := fun i hi => by
  have hi' : i < g.nodes.toList.length := by rw [Array.length_toList]; exact hi
  have h1 := checkAigWfList_sound g.A 0 g.nodes.toList h i hi'
  simp only [Nat.zero_add, Array.getElem_toList] at h1
  exact h1

private theorem u32_and1_lt2 (l : UInt32) : (l &&& 1).toNat < 2 := by
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
  exact Nat.mod_lt _ (by decide)

private theorem shiftLit_node (nPi shift : Nat) (l : UInt32)
    (hfit : 2 * ((l >>> 1).toNat + shift) + 1 < 2 ^ 32) :
    ((shiftLit nPi shift l) >>> 1).toNat =
      if (l >>> 1).toNat ≤ nPi then (l >>> 1).toNat else (l >>> 1).toNat + shift := by
  have hb := u32_and1_lt2 l
  unfold shiftLit
  split
  · rfl
  · rw [u32_lsr1_toNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

private theorem shiftLit_pol (nPi shift : Nat) (l : UInt32)
    (hfit : 2 * ((l >>> 1).toNat + shift) + 1 < 2 ^ 32) :
    ((shiftLit nPi shift l) &&& 1) = (l &&& 1) := by
  have hb := u32_and1_lt2 l
  unfold shiftLit
  split
  · rfl
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((UInt32.ofNat (2 * ((l >>> 1).toNat + shift) + (l &&& 1).toNat)) &&& 1).toNat =
      (l &&& 1).toNat
    rw [UInt32.toNat_and, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega

private theorem mergeMiterAig_extends_left (g0 g1 : Aig) : g0 ≤ mergeMiterAig g0 g1 := by
  refine ⟨rfl, by simp [mergeMiterAig], fun i hi => ?_⟩
  have hi' : i < (mergeMiterAig g0 g1).nodes.size := by simp [mergeMiterAig]; omega
  rw [Array.getElem?_eq_getElem hi']
  simp [mergeMiterAig, Array.getElem_append_left hi]

theorem mergeMiterAig_wf {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes) :
    (mergeMiterAig g0 g1).Wf := by
  intro i hi
  simp only [mergeMiterAig, Array.size_append, Array.size_map] at hi
  by_cases hlt : i < g0.nodes.size
  · simp only [mergeMiterAig, Array.getElem_append_left hlt]
    exact hwf0 i hlt
  · have hge : g0.nodes.size ≤ i := Nat.le_of_not_lt hlt
    have hk : i - g0.nodes.size < g1.nodes.size := by omega
    simp only [mergeMiterAig, Array.getElem_append_right hge, Array.getElem_map]
    have hgate := hwf1 (i - g0.nodes.size) hk
    have hmax : cecMaxNodes = 0x04000000 := rfl
    rw [shiftLit_node g0.A g0.nodes.size _ (by omega),
      shiftLit_node g0.A g0.nodes.size _ (by omega)]
    constructor <;> split <;> omega

theorem mergeMiterProb_wf {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hA : g0.A = g1.A)
    (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (hne : 1 ≤ outs0.length) (hle : outs0.length ≤ cecMaxOut) (hlen : outs0.length = outs1.length)
    (ho0 : ∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (ho1 : ∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) :
    ProbWf (mergeMiterProb g0 outs0 g1 outs1) := by
  have hzipLen : (mergeMiterProb g0 outs0 g1 outs1).outs.length = outs0.length := by
    simp [mergeMiterProb, List.length_zip, hlen]
  refine ⟨mergeMiterAig_wf hwf0 hwf1 hA hbd, ?_, by omega, by omega, ?_⟩
  · simp only [mergeMiterProb, mergeMiterAig, Array.size_append, Array.size_map]; omega
  · intro q hq
    simp only [mergeMiterProb, List.mem_iff_getElem] at hq
    rcases hq with ⟨k, hk, rfl⟩
    simp only [List.length_zip, List.length_map, hlen, Nat.min_self] at hk
    have hk0 : k < outs0.length := by omega
    have hk1 : k < outs1.length := by omega
    simp only [List.getElem_zip, List.getElem_map]
    have h0 := ho0 outs0[k] (List.getElem_mem hk0)
    have h1 := ho1 outs1[k] (List.getElem_mem hk1)
    have hmax : cecMaxNodes = 0x04000000 := rfl
    simp only [mergeMiterProb, mergeMiterAig, Array.size_append, Array.size_map]
    rw [shiftLit_node g0.A g0.nodes.size outs1[k] (by omega)]
    refine ⟨by omega, ?_⟩
    split <;> omega

private theorem mergeMiterAig_evalNode_right {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (ρ : Nat → Bool) :
    ∀ n, n < g1.A + 1 + g1.nodes.size →
      (mergeMiterAig g0 g1).evalNode ρ (if n ≤ g0.A then n else n + g0.nodes.size) =
        g1.evalNode ρ n := by
  have hwfM := mergeMiterAig_wf hwf0 hwf1 hA hbd
  have hmax : cecMaxNodes = 0x04000000 := rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h0 : n = 0
    · subst h0; simp only [Nat.zero_le, ↓reduceIte, Aig.evalNode_zero]
    · by_cases hpi : n ≤ g0.A
      · simp only [hpi, ↓reduceIte]
        rw [Aig.evalNode_atom (mergeMiterAig g0 g1) ρ (by omega) hpi,
          Aig.evalNode_atom g1 ρ (by omega) (by omega)]
      · simp only [hpi, ↓reduceIte]
        let idx := n - (g0.A + 1)
        have hidx : idx < g1.nodes.size := by omega
        have hn_eq : n = g1.A + 1 + idx := by omega
        have hshift_eq : n + g0.nodes.size = (mergeMiterAig g0 g1).A + 1 + (g0.nodes.size + idx) :=
          by simp only [mergeMiterAig]; omega
        have hgateIdx : g0.nodes.size + idx < (mergeMiterAig g0 g1).nodes.size := by
          simp only [mergeMiterAig, Array.size_append, Array.size_map]; omega
        rw [hshift_eq, Aig.evalNode_gate hwfM ρ hgateIdx]
        conv => rhs; rw [hn_eq, Aig.evalNode_gate hwf1 ρ hidx]
        have hnodeEq :
            (mergeMiterAig g0 g1).nodes[g0.nodes.size + idx]'hgateIdx =
              (shiftLit g0.A g0.nodes.size (g1.nodes[idx]'hidx).1,
               shiftLit g0.A g0.nodes.size (g1.nodes[idx]'hidx).2) := by
          simp only [mergeMiterAig, Array.getElem_append_right (Nat.le_add_right _ _),
            Array.getElem_map, Nat.add_sub_cancel_left]
        rw [hnodeEq]
        have hfan := hwf1 idx hidx
        have hlt1 : ((g1.nodes[idx]'hidx).1 >>> 1).toNat < n := by omega
        have hlt2 : ((g1.nodes[idx]'hidx).2 >>> 1).toNat < n := by omega
        have hfit1 : 2 * (((g1.nodes[idx]'hidx).1 >>> 1).toNat + g0.nodes.size) + 1 < 2 ^ 32 := by
          omega
        have hfit2 : 2 * (((g1.nodes[idx]'hidx).2 >>> 1).toNat + g0.nodes.size) + 1 < 2 ^ 32 := by
          omega
        simp only [Aig.evalLit, shiftLit_node g0.A g0.nodes.size _ hfit1,
          shiftLit_pol g0.A g0.nodes.size _ hfit1,
          shiftLit_node g0.A g0.nodes.size _ hfit2,
          shiftLit_pol g0.A g0.nodes.size _ hfit2]
        rw [ih _ hlt1 (by omega), ih _ hlt2 (by omega)]

theorem mergeMiterAig_evalLit_right {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (ρ : Nat → Bool) {l : UInt32} (hl : (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) :
    (mergeMiterAig g0 g1).evalLit ρ (shiftLit g0.A g0.nodes.size l) = g1.evalLit ρ l := by
  have hmax : cecMaxNodes = 0x04000000 := rfl
  simp only [Aig.evalLit, shiftLit_node g0.A g0.nodes.size l (by omega),
    shiftLit_pol g0.A g0.nodes.size l (by omega)]
  rw [mergeMiterAig_evalNode_right hwf0 hwf1 hA hbd ρ (l >>> 1).toNat hl]

theorem mergeMiter_equiv {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hA : g0.A = g1.A)
    (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (hlen : outs0.length = outs1.length)
    (ho0 : ∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (ho1 : ∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size)
    (hm : MiterEquiv (mergeMiterProb g0 outs0 g1 outs1).toMiter) :
    ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
      g0.evalLit ρ outs0[i] = g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) := by
  intro ρ i hi
  have hi1 : i < outs1.length := hlen ▸ hi
  have hmem : (outs0[i], shiftLit g0.A g0.nodes.size outs1[i]) ∈
      (mergeMiterProb g0 outs0 g1 outs1).toMiter.outs := by
    simp only [mergeMiterProb, CecProb.toMiter, List.mem_iff_getElem]
    refine ⟨i, by simp [List.length_zip, hlen, hi1], by simp [List.getElem_zip]⟩
  have heq := hm ρ _ hmem
  dsimp only [mergeMiterProb, CecProb.toMiter] at heq
  have hExt := Aig.evalLit_extend_node (ρ := ρ) (mergeMiterAig_extends_left g0 g1)
    (ho0 outs0[i] (List.getElem_mem hi))
  rw [hExt,
    mergeMiterAig_evalLit_right hwf0 hwf1 hA hbd ρ (ho1 outs1[i] (List.getElem_mem hi1))] at heq
  exact heq

theorem elim_checkMergePairWf {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (h : checkMergePairWf g0 outs0 g1 outs1 = true) :
    g0.Wf ∧ g1.Wf ∧ g0.A = g1.A ∧
      g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes ∧
      1 ≤ outs0.length ∧ outs0.length ≤ cecMaxOut ∧ outs0.length = outs1.length ∧
      (∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size) ∧
      (∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) := by
  simp only [checkMergePairWf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hA⟩, hbd⟩, hne⟩, hle⟩, hlen⟩, ho0⟩, ho1⟩
  exact ⟨aigWf_of_checkAigWf h0, aigWf_of_checkAigWf h1, hA, hbd, hne, hle, hlen, ho0, ho1⟩

/-- Exact atom-valuation agreement between `Cec.Netlist.encodeEnv` and `AigerSeq.aigEnv`. -/
theorem encodeEnv_eq_aigEnv (nl : ElabNetlist)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    encodeEnv nl inp st = AigerSeq.aigEnv inp st := by
  funext n
  unfold encodeEnv AigerSeq.aigEnv
  by_cases h0 : n = 0
  · subst h0; simp
  · have h0f : (n == 0) = false := beq_false_of_ne h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : n - 1 < nl.piIds.size
    · have ha : 1 ≤ n ∧ n ≤ nl.piIds.size := ⟨by omega, by omega⟩
      simp only [h1, ha.1, ha.2, and_self, ↓reduceDIte]
    · have ha : ¬ (1 ≤ n ∧ n ≤ nl.piIds.size) := by omega
      simp only [h1, ha, ↓reduceDIte]
      by_cases h2 : n - 1 - nl.piIds.size < nl.flops.size
      · have hb : nl.piIds.size + 1 ≤ n ∧ n ≤ nl.piIds.size + nl.flops.size := ⟨by omega, by omega⟩
        simp only [h2, hb.1, hb.2, and_self, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      · have hb : ¬ (nl.piIds.size + 1 ≤ n ∧ n ≤ nl.piIds.size + nl.flops.size) := by omega
        simp only [h2, hb, ↓reduceDIte]

theorem evalComb_getD_eq_evalCombBits (g : AigerSeq) (inp : Bits g.I) (j : Fin g.O) :
    (g.evalComb fun k => if hk : k < g.I then inp ⟨k, hk⟩ else false).getD j.val false =
      evalCombBits g inp j := by
  have hlen : j.val < (g.evalComb fun k => if hk : k < g.I then inp ⟨k, hk⟩ else false).length := by
    simp [AigerSeq.evalComb]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [AigerSeq.evalComb, List.getElem_ofFn, evalCombBits]
  have hfn : (fun i : Fin g.I => if hk : i.val < g.I then inp ⟨i.val, hk⟩ else false) = inp := by
    funext i; simp [i.isLt]
  rw [hfn]

/-! ## 3. Zero-Axiom Kernel FRAIG Bridges (`BvFraigVerify.verifyCecFraig`, `<= std3`) -/

private theorem traceEquiv_eq_left {c1 c1' c2 : SeqCircuit} (heq : c1 = c1')
    {hIn : c2.nIn = c1.nIn} {hOut : c2.nOut = c1.nOut}
    {R0 : Bits c1.nReg → Bits c2.nReg → Prop}
    {hIn' : c2.nIn = c1'.nIn} {hOut' : c2.nOut = c1'.nOut}
    {R0' : Bits c1'.nReg → Bits c2.nReg → Prop}
    (hR : ∀ sG sI, R0' (Bits.cast (congrArg SeqCircuit.nReg heq) sG) sI → R0 sG sI)
    (h : TraceEquiv c1 c2 hIn hOut R0) :
    TraceEquiv c1' c2 hIn' hOut' R0' := by
  subst heq
  intro sG0 sI0 hG hI hR0 tr _trI hAG hAI t
  exact h sG0 sI0 hG hI (hR sG0 sI0 hR0) tr hAG hAI t

private theorem traceEquiv_eq_both {c1 c1' c2 c2' : SeqCircuit}
    (heq1 : c1 = c1') (heq2 : c2 = c2')
    {hIn : c2.nIn = c1.nIn} {hOut : c2.nOut = c1.nOut}
    {R0 : Bits c1.nReg → Bits c2.nReg → Prop}
    {hIn' : c2'.nIn = c1'.nIn} {hOut' : c2'.nOut = c1'.nOut}
    {R0' : Bits c1'.nReg → Bits c2'.nReg → Prop}
    (hR : ∀ sG sI, R0' (Bits.cast (congrArg SeqCircuit.nReg heq1) sG)
      (Bits.cast (congrArg SeqCircuit.nReg heq2) sI) → R0 sG sI)
    (h : TraceEquiv c1 c2 hIn hOut R0) :
    TraceEquiv c1' c2' hIn' hOut' R0' := by
  subst heq1 heq2
  intro sG0 sI0 hG hI hR0 tr _trI hAG hAI t
  exact h sG0 sI0 hG hI (hR sG0 sI0 hR0) tr hAG hAI t

private theorem fin_cast_symm_self {m n : Nat} (h : m = n) (i : Fin n) :
    (i.cast h.symm).cast h = i := rfl

/-- Pure `<= std3` combinational equivalence of two `WordCombModule`s via `verifyCecFraig`. -/
theorem wordComb_eq_of_fraig {In Out : List Nat}
    (m1 m2 : WordCombModule In Out) (hwf1 : m1.checkWf = true) (hwf2 : m2.checkWf = true)
    {g1 g2 : AigerSeq}
    (hc1 : compileWordToAigSeq m1 = some g1) (hc2 : compileWordToAigSeq m2 = some g2)
    (hchk : checkMergePairWf g1.toAig g1.outs.toList g2.toAig g2.outs.toList = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g1.toAig g1.outs.toList g2.toAig g2.outs.toList) steps = true) :
    ∀ ins : BitVecs In, m1.evalComb ins = m2.evalComb ins := by
  obtain ⟨hw1, hw2, hA, hbd, hne, hle, hlen, ho1, ho2⟩ := elim_checkMergePairWf hchk
  have hm := verifyCecFraig_sound (mergeMiterProb_wf hw1 hw2 hA hbd hne hle hlen ho1 ho2) hver
  have heq := mergeMiter_equiv hw1 hw2 hA hbd hlen ho1 ho2 hm
  obtain ⟨_, hI1, hL1, hO1, _, _⟩ := compileWordToAigSeq_sound m1 hwf1 hc1
  obtain ⟨_, hI2, hL2, hO2, _, _⟩ := compileWordToAigSeq_sound m2 hwf2 hc2
  intro ins
  apply packBits_injective
  funext j
  obtain ⟨hI1', hL1', hO1', hev1⟩ := compileWordToAigSeq_eval_eq m1 hwf1 hc1
  obtain ⟨hI2', hL2', hO2', hev2⟩ := compileWordToAigSeq_eval_eq m2 hwf2 hc2
  have ho1' := congrFun (hev1 ins ()).2 (j.cast hO1'.symm)
  have ho2' := congrFun (hev2 ins ()).2 (j.cast hO2'.symm)
  simp only [Bits.cast, fin_cast_symm_self] at ho1' ho2'
  have hj1 : j.val < g1.outs.toList.length := by
    have := (compileWordToAigSeq_sound m1 hwf1 hc1).1.outs_sz; simp [this, hO1, j.isLt]
  have hj2 : j.val < g2.outs.toList.length := by
    have := (compileWordToAigSeq_sound m2 hwf2 hc2).1.outs_sz; simp [this, hO2, j.isLt]
  have hρ :
      AigerSeq.aigEnv (Bits.cast hI1'.symm (packBits ins)) (Bits.cast hL1'.symm (packBits ())) =
      AigerSeq.aigEnv (Bits.cast hI2'.symm (packBits ins)) (Bits.cast hL2'.symm (packBits ())) := by
    funext n
    unfold AigerSeq.aigEnv
    have hL10 : g1.L = 0 := hL1
    have hL20 : g2.L = 0 := hL2
    by_cases hn : 1 ≤ n ∧ n ≤ g1.I
    · have hn2 : 1 ≤ n ∧ n ≤ g2.I := by omega
      simp only [hn.1, hn.2, hn2.2, and_self, ↓reduceDIte, Bits.cast]
      congr 1
    · have hn2 : ¬ (1 ≤ n ∧ n ≤ g2.I) := by omega
      have hnl1 : ¬ (g1.I + 1 ≤ n ∧ n ≤ g1.I + g1.L) := by omega
      have hnl2 : ¬ (g2.I + 1 ≤ n ∧ n ≤ g2.I + g2.L) := by omega
      simp only [hn, hn2, hnl1, hnl2, ↓reduceDIte]
  have hmbit := heq (AigerSeq.aigEnv (Bits.cast hI1'.symm (packBits ins))
    (Bits.cast hL1'.symm (packBits ()))) j.val hj1
  have hg1_get : g1.outs.getD j.val 0 = g1.outs.toList[j.val] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj1)]
  have hg2_get : g2.outs.getD j.val 0 = g2.outs.toList[j.val] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj2)]
  dsimp only [WordModule.evalComb, WordModule.step]
  rw [← ho1', ← ho2']
  unfold AigerSeq.evalLit
  simp only [Fin.val_cast]
  rw [hg1_get, hg2_get, ← hρ]
  exact hmbit

/-- Pure `<= std3` sequential `TraceEquiv` between two `WordModule`s via `verifyCecFraig`
on `buildStepMiterProb` (under arbitrary `RMap`). -/
theorem wordSeq_traceEquiv_of_fraig {In Reg1 Reg2 Out : List Nat}
    (m1 : WordModule In Reg1 Out) (m2 : WordModule In Reg2 Out)
    (hwf1 : m1.checkWf = true) (hwf2 : m2.checkWf = true)
    {g1 g2 : AigerSeq}
    (hc1 : compileWordToAigSeq m1 = some g1) (hc2 : compileWordToAigSeq m2 = some g2)
    {rm : RMap} (hrm : rm.Wf g1.I g1.L g2.L)
    {p : CecProb} (hp : buildStepMiterProb g1 g2 rm = some p)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel p steps = true) :
    ∃ (hrm' : rm.Wf In.sum Reg1.sum Reg2.sum),
      TraceEquiv (m1.toSeqCircuit rm.piConsts) (m2.toSeqCircuit rm.piConsts)
        rfl rfl (rm.toRegCorr Reg1.sum Reg2.sum hrm').Rel := by
  obtain ⟨hg1, hI1, hL1, hO1, _, hcirc1⟩ := compileWordToAigSeq_sound m1 hwf1 hc1
  obtain ⟨hg2, hI2, hL2, hO2, _, hcirc2⟩ := compileWordToAigSeq_sound m2 hwf2 hc2
  have hpwf := buildStepMiterProb_wf hg1 hg2 hrm hp
  have hm := verifyCecFraig_sound hpwf hver
  have hte := aigPair_stepMiter_implies_traceEquiv hg1 hg2 hrm hp
    (hI2.trans hI1.symm) (hO2.trans hO1.symm) hm
  have hrm' : rm.Wf In.sum Reg1.sum Reg2.sum := by rwa [hI1, hL1, hL2] at hrm
  refine ⟨hrm', ?_⟩
  have hc1' := hcirc1 rm.piConsts
  have hc2' := hcirc2 rm.piConsts
  cases g1; cases g2
  dsimp only at hI1 hL1 hO1 hI2 hL2 hO2 hrm hte hc1' hc2'
  subst hI1 hL1 hO1 hI2 hL2 hO2
  exact traceEquiv_eq_both hc1' hc2' (fun _ _ h => h) hte

/-- Pure `<= std3` sequential `TraceEquiv` from reset (`fun _ _ => True`) via `verifyCecFraig`
plus `ResetCompat` (eliminating initial-state correspondence assumptions). -/
theorem wordSeq_traceEquiv_from_reset_of_fraig {In Reg1 Reg2 Out : List Nat}
    (m1 : WordModule In Reg1 Out) (m2 : WordModule In Reg2 Out)
    (hwf1 : m1.checkWf = true) (hwf2 : m2.checkWf = true)
    {g1 g2 : AigerSeq}
    (hc1 : compileWordToAigSeq m1 = some g1) (hc2 : compileWordToAigSeq m2 = some g2)
    {rm : RMap} (hrm : rm.Wf g1.I g1.L g2.L) (hrst : ResetCompat g1 g2 rm)
    {p : CecProb} (hp : buildStepMiterProb g1 g2 rm = some p)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel p steps = true) :
    TraceEquiv (m1.toSeqCircuit rm.piConsts) (m2.toSeqCircuit rm.piConsts)
      rfl rfl (fun _ _ => True) := by
  obtain ⟨hg1, hI1, hL1, hO1, _, hcirc1⟩ := compileWordToAigSeq_sound m1 hwf1 hc1
  obtain ⟨hg2, hI2, hL2, hO2, _, hcirc2⟩ := compileWordToAigSeq_sound m2 hwf2 hc2
  have hpwf := buildStepMiterProb_wf hg1 hg2 hrm hp
  have hm := verifyCecFraig_sound hpwf hver
  have hte := aigPair_stepMiter_implies_traceEquiv_from_reset hg1 hg2 hrm hrst hp
    (hI2.trans hI1.symm) (hO2.trans hO1.symm) hm
  have hc1' := hcirc1 rm.piConsts
  have hc2' := hcirc2 rm.piConsts
  cases g1; cases g2
  dsimp only at hI1 hL1 hO1 hI2 hL2 hO2 hte hc1' hc2'
  subst hI1 hL1 hO1 hI2 hL2 hO2
  exact traceEquiv_eq_both hc1' hc2' (fun _ _ _ => trivial) hte

/-! ## 4. Direct Structural Gate-Level Netlist Bridges (`lower_step_sound` &
  `lowerElabToAig_sound`) -/

/-- Combinational equivalence between `WordCombModule` and any elaborated structural netlist `nl`
from `MiterEquiv` on `mergeMiterProb` (`Cec.Netlist.lowerElabToAig_sound`, `<= std3`). -/
theorem wordComb_eq_elabNetlist_of_miterEquiv {In Out : List Nat}
    (m : WordCombModule In Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {nl : ElabNetlist} (hnlWf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    (hIn : nl.piIds.size = In.sum) (hReg : nl.flops.size = 0) (hOut : nl.poSigs.size = Out.sum)
    (hchk : checkMergePairWf g.toAig g.outs.toList aig outLits.toList = true)
    (hm : MiterEquiv (mergeMiterProb g.toAig g.outs.toList aig outLits.toList).toMiter) :
    ∀ (ins : BitVecs In) (st : Bits nl.flops.size),
      unpackBits (Bits.cast hOut (evalNetlistOut nl (Bits.cast hIn.symm (packBits ins)) st)) =
        m.evalComb ins := by
  obtain ⟨hw0, hw1, hA, hbd, _, _, hlen, ho0, ho1⟩ := elim_checkMergePairWf hchk
  have heq := mergeMiter_equiv hw0 hw1 hA hbd hlen ho0 ho1 hm
  have hsound := lowerElabToAig_sound hnlWf hlow
  obtain ⟨hgWf, _, hLg, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  obtain ⟨hI', hL', hO', hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  intro ins st
  apply packBits_injective
  rw [packBits_unpackBits]
  funext j
  have hjG : j.val < g.outs.toList.length := by simp [hgWf.outs_sz, hOg, j.isLt]
  have hjN : j.val < outLits.toList.length := by omega
  have hjNs : j.val < outLits.size := by simpa using hjN
  have hjGs : j.val < g.outs.size := by simpa using hjG
  have ho_j := congrFun (hev ins ()).2 (j.cast hO'.symm)
  simp only [Bits.cast, fin_cast_symm_self] at ho_j
  have hnlOut := hsound.2.2 (Bits.cast hIn.symm (packBits ins)) st (j.cast hOut.symm)
  have hρ : encodeEnv nl (Bits.cast hIn.symm (packBits ins)) st =
      AigerSeq.aigEnv (Bits.cast hI'.symm (packBits ins)) (Bits.cast hL'.symm (packBits ())) := by
    rw [encodeEnv_eq_aigEnv]
    funext n
    unfold AigerSeq.aigEnv
    have hL0 : g.L = 0 := hLg
    by_cases hn : 1 ≤ n ∧ n ≤ nl.piIds.size
    · have hn' : 1 ≤ n ∧ n ≤ g.I := by omega
      simp only [hn.1, hn.2, hn'.2, and_self, ↓reduceDIte, Bits.cast]
      congr 1
    · have hn' : ¬ (1 ≤ n ∧ n ≤ g.I) := by omega
      have hnl1 : ¬ (nl.piIds.size + 1 ≤ n ∧ n ≤ nl.piIds.size + nl.flops.size) := by omega
      have hnl2 : ¬ (g.I + 1 ≤ n ∧ n ≤ g.I + g.L) := by omega
      simp only [hn, hn', hnl1, hnl2, ↓reduceDIte]
  have hmbit := heq (AigerSeq.aigEnv (Bits.cast hI'.symm (packBits ins))
    (Bits.cast hL'.symm (packBits ()))) j.val hjG
  simp only [Bits.cast]
  dsimp only [WordModule.evalComb, WordModule.step]
  change evalNetlistOut nl (Bits.cast hIn.symm (packBits ins)) st (j.cast hOut.symm) =
    packBits (readHVecBv (m.evalEnv ins ()) m.outSlots Out 0) j
  rw [← hnlOut, ← ho_j, hρ]
  have hgGet : g.outs.getD j.val 0 = g.outs.toList[j.val] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjGs]
  have hnGet : outLits.getD j.val 0 = outLits.toList[j.val] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjNs]
  unfold AigerSeq.evalLit
  simp only [Fin.val_cast]
  rw [hgGet, hnGet]
  exact hmbit.symm

/-- Zero-axiom (`<= std3`) combinational equivalence between `WordCombModule` and an elaborated
structural gate-level netlist closed by `BvFraigVerify.verifyCecFraig`. -/
theorem wordComb_eq_elabNetlist_of_fraig {In Out : List Nat}
    (m : WordCombModule In Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {nl : ElabNetlist} (hnlWf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    (hIn : nl.piIds.size = In.sum) (hReg : nl.flops.size = 0) (hOut : nl.poSigs.size = Out.sum)
    (hchk : checkMergePairWf g.toAig g.outs.toList aig outLits.toList = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig g.outs.toList aig outLits.toList) steps = true) :
    ∀ (ins : BitVecs In) (st : Bits nl.flops.size),
      unpackBits (Bits.cast hOut (evalNetlistOut nl (Bits.cast hIn.symm (packBits ins)) st)) =
        m.evalComb ins := by
  obtain ⟨hw0, hw1, hA, hbd, hne, hle, hlen, ho0, ho1⟩ := elim_checkMergePairWf hchk
  have hm := verifyCecFraig_sound (mergeMiterProb_wf hw0 hw1 hA hbd hne hle hlen ho0 ho1) hver
  exact wordComb_eq_elabNetlist_of_miterEquiv m hwf hc hnlWf hlow hIn hReg hOut hchk hm

/-- Zero-axiom (`<= std3`) combinational equivalence directly via `Cec.Netlist.lower_step_sound`
from a parsed structural `NetlistModule` (`lowerNetlist vmod lib = .ok lc`). -/
theorem wordComb_eq_loweredNetlist_of_fraig {In Out : List Nat}
    (m : WordCombModule In Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {vmod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlow : lowerNetlist vmod lib = .ok lc)
    (hIn : lc.elabNet.piIds.size = In.sum) (hReg : lc.elabNet.flops.size = 0)
    (hOut : lc.elabNet.poSigs.size = Out.sum)
    (hchk : checkMergePairWf g.toAig g.outs.toList lc.aig lc.outLits.toList = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig g.outs.toList lc.aig lc.outLits.toList) steps = true) :
    ∀ (ins : BitVecs In) (st : Bits lc.elabNet.flops.size),
      unpackBits (Bits.cast hOut
        (evalNetlistOut lc.elabNet (Bits.cast hIn.symm (packBits ins)) st)) = m.evalComb ins := by
  obtain ⟨hw0, hw1, hA, hbd, hne, hle, hlen, ho0, ho1⟩ := elim_checkMergePairWf hchk
  have hm := verifyCecFraig_sound (mergeMiterProb_wf hw0 hw1 hA hbd hne hle hlen ho0 ho1) hver
  have heq := mergeMiter_equiv hw0 hw1 hA hbd hlen ho0 ho1 hm
  have hsound := lower_step_sound vmod lib lc hlow
  obtain ⟨hgWf, _, hLg, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  obtain ⟨hI', hL', hO', hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  intro ins st
  apply packBits_injective
  rw [packBits_unpackBits]
  funext j
  have hjG : j.val < g.outs.toList.length := by simp [hgWf.outs_sz, hOg, j.isLt]
  have hjN : j.val < lc.outLits.toList.length := by omega
  have hjNs : j.val < lc.outLits.size := by simpa using hjN
  have hjGs : j.val < g.outs.size := by simpa using hjG
  have ho_j := congrFun (hev ins ()).2 (j.cast hO'.symm)
  simp only [Bits.cast, fin_cast_symm_self] at ho_j
  have hnlOut := congrFun (hsound.2.2 (Bits.cast hIn.symm (packBits ins)) st) (j.cast hOut.symm)
  dsimp only [LoweredCircuit.toSeqCircuit] at hnlOut
  have hρ : encodeEnv lc.elabNet (Bits.cast hIn.symm (packBits ins)) st =
      AigerSeq.aigEnv (Bits.cast hI'.symm (packBits ins)) (Bits.cast hL'.symm (packBits ())) := by
    rw [encodeEnv_eq_aigEnv]
    funext n; unfold AigerSeq.aigEnv
    have hL0 : g.L = 0 := hLg
    by_cases hn : 1 ≤ n ∧ n ≤ lc.elabNet.piIds.size
    · have hn' : 1 ≤ n ∧ n ≤ g.I := by omega
      simp only [hn.1, hn.2, hn'.2, and_self, ↓reduceDIte, Bits.cast]; congr 1
    · have hn' : ¬ (1 ≤ n ∧ n ≤ g.I) := by omega
      have hnl1 : ¬ (lc.elabNet.piIds.size + 1 ≤ n ∧
        n ≤ lc.elabNet.piIds.size + lc.elabNet.flops.size) := by omega
      have hnl2 : ¬ (g.I + 1 ≤ n ∧ n ≤ g.I + g.L) := by omega
      simp only [hn, hn', hnl1, hnl2, ↓reduceDIte]
  have hmbit := heq (AigerSeq.aigEnv (Bits.cast hI'.symm (packBits ins))
    (Bits.cast hL'.symm (packBits ()))) j.val hjG
  simp only [Bits.cast]
  dsimp only [WordModule.evalComb, WordModule.step]
  change evalNetlistOut lc.elabNet (Bits.cast hIn.symm (packBits ins)) st (j.cast hOut.symm) =
    packBits (readHVecBv (m.evalEnv ins ()) m.outSlots Out 0) j
  rw [← hnlOut, ← ho_j, hρ]
  have hgGet : g.outs.getD j.val 0 = g.outs.toList[j.val] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjGs]
  have hnGet : lc.outLits.getD j.val 0 = lc.outLits.toList[j.val] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjNs]
  unfold AigerSeq.evalLit
  simp only [Fin.val_cast]
  rw [hgGet, hnGet]
  exact hmbit.symm

private theorem aigEnv_cast_eq {I1 L1 I2 L2 : Nat}
    (hI : I1 = I2) (hL : L1 = L2) (inp : Bits I2) (st : Bits L2) :
    AigerSeq.aigEnv (Bits.cast hI.symm inp) (Bits.cast hL.symm st) = AigerSeq.aigEnv inp st := by
  subst hI hL; rfl

private theorem wordSeq_step_core {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {nl : ElabNetlist} {aig : Aig} {nextLits outLits : Array UInt32}
    (hIn : nl.piIds.size = In.sum) (hReg : nl.flops.size = Reg.sum)
    (hOut : nl.poSigs.size = Out.sum)
    (hOutSz : outLits.size = nl.poSigs.size) (hNextSz : nextLits.size = nl.flops.size)
    (hNextOk : ∀ inp st (i : Fin nl.flops.size),
      aig.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0) = evalNetlistNext true nl inp st i)
    (hOutOk : ∀ inp st (j : Fin nl.poSigs.size),
      aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0) = evalNetlistOut nl inp st j)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      aig (outLits.toList ++ nextLits.toList) = true)
    (hm : MiterEquiv (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
      aig (outLits.toList ++ nextLits.toList)).toMiter) :
    let circ := mkElabSeqCircuit nl aig nextLits outLits
    (∀ (ins : BitVecs In) (regs : BitVecs Reg),
      unpackBits (Bits.cast hReg (evalNetlistNext true nl
        (Bits.cast hIn.symm (packBits ins)) (Bits.cast hReg.symm (packBits regs)))) =
        (m.step ins regs).1 ∧
      unpackBits (Bits.cast hOut (evalNetlistOut nl
        (Bits.cast hIn.symm (packBits ins)) (Bits.cast hReg.symm (packBits regs)))) =
        (m.step ins regs).2) ∧
    TraceEquiv (m.toSeqCircuit []) circ hIn hOut (fun sG sI => Bits.cast hReg sI = sG) ∧
    (∀ (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (k : Nat),
      unpackBits (Bits.cast hReg (Cec.Seq.stateAt circ (Bits.cast hReg.symm (packBits s0))
        (fun t => Bits.cast hIn.symm (packBits (tr t))) k)) = m.stepN s0 tr k ∧
      unpackBits (Bits.cast hOut (Cec.Seq.runTrace circ (Bits.cast hReg.symm (packBits s0))
        (fun t => Bits.cast hIn.symm (packBits (tr t))) k).2) = (m.runTrace s0 tr k).2) := by
  intro circ
  obtain ⟨hw0, hw1, hA, hbd, _, _, hlen, ho0, ho1⟩ := elim_checkMergePairWf hchk
  have heq := mergeMiter_equiv hw0 hw1 hA hbd hlen ho0 ho1 hm
  obtain ⟨hgWf, _, hLg, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  obtain ⟨hI', hL', hO', hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  have hStepBits : ∀ (inp : Bits In.sum) (st : Bits Reg.sum),
      Bits.cast hReg (circ.nextState (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)) =
        (m.toSeqCircuit []).nextState inp st ∧
      Bits.cast hOut (circ.outFn (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)) =
        (m.toSeqCircuit []).outFn inp st := by
    intro inp st
    let ins := unpackBits inp
    let regs := unpackBits st
    have hins : packBits ins = inp := packBits_unpackBits inp
    have hregs : packBits regs = st := packBits_unpackBits st
    have hρ : encodeEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st) =
        AigerSeq.aigEnv (Bits.cast hI'.symm inp) (Bits.cast hL'.symm st) := by
      rw [encodeEnv_eq_aigEnv, aigEnv_cast_eq hIn hReg, aigEnv_cast_eq hI' hL']
    have hEval := hev ins regs
    rw [hins, hregs] at hEval
    have hgOLen : g.outs.toList.length = Out.sum := by simp [hgWf.outs_sz, hOg]
    have hgLLen : g.latchNext.toList.length = Reg.sum := by simp [hgWf.latchNext_sz, hLg]
    have hnOLen : outLits.toList.length = Out.sum := by simp [hOutSz, hOut]
    have hnLLen : nextLits.toList.length = Reg.sum := by simp [hNextSz, hReg]
    constructor
    · funext i
      have hi1 := congrFun hEval.1 (i.cast hL'.symm)
      simp only [Bits.cast, fin_cast_symm_self] at hi1
      have hidx : Out.sum + i.val < (g.outs.toList ++ g.latchNext.toList).length := by
        simp [hgOLen, hgLLen, i.isLt]
      have hmbit := heq (AigerSeq.aigEnv (Bits.cast hI'.symm inp) (Bits.cast hL'.symm st))
        (Out.sum + i.val) hidx
      have hLhs : (g.outs.toList ++ g.latchNext.toList)[Out.sum + i.val]'hidx =
          g.latchNext.getD i.val 0 := by
        rw [List.getElem_append_right (by omega)]
        simp only [hgOLen, Nat.add_sub_cancel_left, Array.getElem_toList]
        have hiG : i.val < g.latchNext.size := by rw [hgWf.latchNext_sz, hLg]; exact i.isLt
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiG]
      have hRhs : (outLits.toList ++ nextLits.toList)[Out.sum + i.val]'(hlen ▸ hidx) =
          nextLits.getD i.val 0 := by
        rw [List.getElem_append_right (by omega)]
        simp only [hnOLen, Nat.add_sub_cancel_left, Array.getElem_toList]
        have hiN : i.val < nextLits.size := by omega
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hiN]
      rw [hLhs, hRhs] at hmbit
      simp only [circ, mkElabSeqCircuit, WordModule.toSeqCircuit, Bits.cast]
      change aig.evalLit (encodeEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st))
          (nextLits.getD i.val 0) =
        packBits (readHVecBv (m.evalEnv ins regs) m.nextRegSlots Reg 0) i
      rw [hρ, ← hi1]
      exact hmbit.symm
    · funext j
      have hj1 := congrFun hEval.2 (j.cast hO'.symm)
      simp only [Bits.cast, fin_cast_symm_self] at hj1
      have hidx : j.val < (g.outs.toList ++ g.latchNext.toList).length := by
        simp [hgOLen]; omega
      have hmbit := heq (AigerSeq.aigEnv (Bits.cast hI'.symm inp) (Bits.cast hL'.symm st))
        j.val hidx
      have hLhs : (g.outs.toList ++ g.latchNext.toList)[j.val]'hidx = g.outs.getD j.val 0 := by
        rw [List.getElem_append_left (by omega)]
        simp only [Array.getElem_toList]
        have hjG : j.val < g.outs.size := by rw [hgWf.outs_sz, hOg]; exact j.isLt
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjG]
      have hRhs : (outLits.toList ++ nextLits.toList)[j.val]'(hlen ▸ hidx) =
          outLits.getD j.val 0 := by
        rw [List.getElem_append_left (by omega)]
        simp only [Array.getElem_toList]
        have hjN : j.val < outLits.size := by omega
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN]
      rw [hLhs, hRhs] at hmbit
      simp only [circ, mkElabSeqCircuit, WordModule.toSeqCircuit, Bits.cast]
      change aig.evalLit (encodeEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st))
          (outLits.getD j.val 0) = packBits (readHVecBv (m.evalEnv ins regs) m.outSlots Out 0) j
      rw [hρ, ← hj1]
      exact hmbit.symm
  have hStepMiter : StepMiterHolds (m.toSeqCircuit []) circ hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG) (fun _ _ => True) := by
    intro inp sG sI _inpI _ _ hR _
    have hsI : sI = Bits.cast hReg.symm sG := (Bits.cast_eq_iff hReg sI sG).mp hR
    subst hsI
    have hsb := hStepBits inp sG
    exact ⟨hsb.2, hsb.1, trivial⟩
  have hTE : TraceEquiv (m.toSeqCircuit []) circ hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG) := by
    intro sG0 sI0 hG hI hR0 tr _trI hAG hAI t
    exact simStep_implies_traceEquiv hStepMiter sG0 sI0 hG hI ⟨hR0, trivial⟩ tr hAG hAI t
  refine ⟨?_, hTE, ?_⟩
  · intro ins regs
    have hsb := hStepBits (packBits ins) (packBits regs)
    constructor
    · apply packBits_injective
      rw [packBits_unpackBits]
      have h1 : Bits.cast hReg (evalNetlistNext true nl (Bits.cast hIn.symm (packBits ins))
          (Bits.cast hReg.symm (packBits regs))) =
          Bits.cast hReg (circ.nextState (Bits.cast hIn.symm (packBits ins))
          (Bits.cast hReg.symm (packBits regs))) := by
        funext i; exact (hNextOk _ _ _).symm
      rw [h1, hsb.1]
      simp [WordModule.toSeqCircuit, unpackBits_packBits]
    · apply packBits_injective
      rw [packBits_unpackBits]
      have h2 : Bits.cast hOut (evalNetlistOut nl (Bits.cast hIn.symm (packBits ins))
          (Bits.cast hReg.symm (packBits regs))) =
          Bits.cast hOut (circ.outFn (Bits.cast hIn.symm (packBits ins))
          (Bits.cast hReg.symm (packBits regs))) := by
        funext j; exact (hOutOk _ _ _).symm
      rw [h2, hsb.2]
      simp [WordModule.toSeqCircuit, unpackBits_packBits]
  · intro s0 tr k
    have hStInv : ∀ t,
        Bits.cast hReg (Cec.Seq.stateAt circ (Bits.cast hReg.symm (packBits s0))
          (fun j => Bits.cast hIn.symm (packBits (tr j))) t) =
        packBits (m.stepN s0 tr t) := by
      intro t
      induction t with
      | zero =>
        change Bits.cast hReg (Bits.cast hReg.symm (packBits s0)) = packBits s0
        funext _; rfl
      | succ t ih =>
        have hsEq : Cec.Seq.stateAt circ (Bits.cast hReg.symm (packBits s0))
            (fun j => Bits.cast hIn.symm (packBits (tr j))) t =
            Bits.cast hReg.symm (packBits (m.stepN s0 tr t)) :=
          (Bits.cast_eq_iff hReg _ _).mp ih
        change Bits.cast hReg (circ.nextState (Bits.cast hIn.symm (packBits (tr t)))
            (Cec.Seq.stateAt circ (Bits.cast hReg.symm (packBits s0))
              (fun j => Bits.cast hIn.symm (packBits (tr j))) t)) =
          packBits (m.step (tr t) (m.stepN s0 tr t)).1
        rw [hsEq]
        exact (hStepBits (packBits (tr t)) (packBits (m.stepN s0 tr t))).1.trans
          (by simp [WordModule.toSeqCircuit, unpackBits_packBits])
    have hStK := hStInv k
    constructor
    · rw [hStK, unpackBits_packBits]
    · have hsEq : Cec.Seq.stateAt circ (Bits.cast hReg.symm (packBits s0))
          (fun j => Bits.cast hIn.symm (packBits (tr j))) k =
          Bits.cast hReg.symm (packBits (m.stepN s0 tr k)) :=
        (Bits.cast_eq_iff hReg _ _).mp hStK
      change unpackBits (Bits.cast hOut (circ.outFn (Bits.cast hIn.symm (packBits (tr k)))
          (Cec.Seq.stateAt circ (Bits.cast hReg.symm (packBits s0))
            (fun j => Bits.cast hIn.symm (packBits (tr j))) k))) =
        (m.step (tr k) (m.stepN s0 tr k)).2
      rw [hsEq]
      have hOutK := (hStepBits (packBits (tr k)) (packBits (m.stepN s0 tr k))).2
      exact (congrArg unpackBits hOutK).trans
        (by simp [WordModule.toSeqCircuit, unpackBits_packBits])

/-- Zero-axiom (`<= std3`) sequential step & cycle-for-cycle `TraceEquiv` between a `WordModule`
and an elaborated structural gate-level netlist (`Cec.Netlist.lowerElabToAig_sound`), closed by
`BvFraigVerify.verifyCecFraig`. -/
theorem wordSeq_traceEquiv_elabNetlist_of_fraig {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {nl : ElabNetlist} (hnlWf : checkElabWf nl = true)
    {aig : Aig} {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = .ok (aig, nextLits, outLits))
    (hIn : nl.piIds.size = In.sum) (hReg : nl.flops.size = Reg.sum)
    (hOut : nl.poSigs.size = Out.sum)
    (hOutSz : outLits.size = nl.poSigs.size) (hNextSz : nextLits.size = nl.flops.size)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      aig (outLits.toList ++ nextLits.toList) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
        aig (outLits.toList ++ nextLits.toList)) steps = true) :
    let circ := mkElabSeqCircuit nl aig nextLits outLits
    (∀ (ins : BitVecs In) (regs : BitVecs Reg),
      unpackBits (Bits.cast hReg (evalNetlistNext true nl
        (Bits.cast hIn.symm (packBits ins)) (Bits.cast hReg.symm (packBits regs)))) =
        (m.step ins regs).1 ∧
      unpackBits (Bits.cast hOut (evalNetlistOut nl
        (Bits.cast hIn.symm (packBits ins)) (Bits.cast hReg.symm (packBits regs)))) =
        (m.step ins regs).2) ∧
    TraceEquiv (m.toSeqCircuit []) circ hIn hOut (fun sG sI => Bits.cast hReg sI = sG) ∧
    (∀ (s0 : BitVecs Reg) (tr : Nat → BitVecs In) (k : Nat),
      unpackBits (Bits.cast hReg (Cec.Seq.stateAt circ (Bits.cast hReg.symm (packBits s0))
        (fun t => Bits.cast hIn.symm (packBits (tr t))) k)) = m.stepN s0 tr k ∧
      unpackBits (Bits.cast hOut (Cec.Seq.runTrace circ (Bits.cast hReg.symm (packBits s0))
        (fun t => Bits.cast hIn.symm (packBits (tr t))) k).2) = (m.runTrace s0 tr k).2) := by
  obtain ⟨hw0, hw1, hA, hbd, hne, hle, hlen, ho0, ho1⟩ := elim_checkMergePairWf hchk
  have hm := verifyCecFraig_sound (mergeMiterProb_wf hw0 hw1 hA hbd hne hle hlen ho0 ho1) hver
  have hsound := lowerElabToAig_sound hnlWf hlow
  exact wordSeq_step_core m hwf hc hIn hReg hOut hOutSz hNextSz hsound.2.1 hsound.2.2 hchk hm

/-- Zero-axiom (`<= std3`) sequential step & `TraceEquiv` via `Cec.Netlist.lower_step_sound`
from a parsed structural `NetlistModule` (`lowerNetlist vmod lib = .ok lc`). -/
theorem wordSeq_traceEquiv_loweredNetlist_of_fraig {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {vmod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlow : lowerNetlist vmod lib = .ok lc)
    (hIn : lc.elabNet.piIds.size = In.sum) (hReg : lc.elabNet.flops.size = Reg.sum)
    (hOut : lc.elabNet.poSigs.size = Out.sum)
    (hOutSz : lc.outLits.size = lc.elabNet.poSigs.size)
    (hNextSz : lc.nextLits.size = lc.elabNet.flops.size)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      lc.aig (lc.outLits.toList ++ lc.nextLits.toList) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
        lc.aig (lc.outLits.toList ++ lc.nextLits.toList)) steps = true) :
    (∀ (ins : BitVecs In) (regs : BitVecs Reg),
      unpackBits (Bits.cast hReg (evalNetlistNext true lc.elabNet
        (Bits.cast hIn.symm (packBits ins)) (Bits.cast hReg.symm (packBits regs)))) =
        (m.step ins regs).1 ∧
      unpackBits (Bits.cast hOut (evalNetlistOut lc.elabNet
        (Bits.cast hIn.symm (packBits ins)) (Bits.cast hReg.symm (packBits regs)))) =
        (m.step ins regs).2) ∧
    TraceEquiv (m.toSeqCircuit []) lc.toSeqCircuit hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG) := by
  obtain ⟨hw0, hw1, hA, hbd, hne, hle, hlen, ho0, ho1⟩ := elim_checkMergePairWf hchk
  have hm := verifyCecFraig_sound (mergeMiterProb_wf hw0 hw1 hA hbd hne hle hlen ho0 ho1) hver
  have hsound := lower_step_sound vmod lib lc hlow
  have hNextOk : ∀ inp st (i : Fin lc.elabNet.flops.size),
      lc.aig.evalLit (encodeEnv lc.elabNet inp st) (lc.nextLits.getD i.val 0) =
        evalNetlistNext true lc.elabNet inp st i := fun inp st i =>
    congrFun (hsound.2.1 inp st) i
  have hOutOk : ∀ inp st (j : Fin lc.elabNet.poSigs.size),
      lc.aig.evalLit (encodeEnv lc.elabNet inp st) (lc.outLits.getD j.val 0) =
        evalNetlistOut lc.elabNet inp st j := fun inp st j =>
    congrFun (hsound.2.2 inp st) j
  have hCore := wordSeq_step_core m hwf hc hIn hReg hOut hOutSz hNextSz hNextOk hOutOk hchk hm
  exact ⟨hCore.1, hCore.2.1⟩

/-- Alias for `wordSeq_traceEquiv_loweredNetlist_of_fraig`. -/
theorem wordSeq_eq_loweredNetlist_of_fraig {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {vmod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlow : lowerNetlist vmod lib = .ok lc)
    (hIn : lc.elabNet.piIds.size = In.sum) (hReg : lc.elabNet.flops.size = Reg.sum)
    (hOut : lc.elabNet.poSigs.size = Out.sum)
    (hOutSz : lc.outLits.size = lc.elabNet.poSigs.size)
    (hNextSz : lc.nextLits.size = lc.elabNet.flops.size)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      lc.aig (lc.outLits.toList ++ lc.nextLits.toList) = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
        lc.aig (lc.outLits.toList ++ lc.nextLits.toList)) steps = true) :
    (∀ (ins : BitVecs In) (regs : BitVecs Reg),
      unpackBits (Bits.cast hReg (evalNetlistNext true lc.elabNet
        (Bits.cast hIn.symm (packBits ins)) (Bits.cast hReg.symm (packBits regs)))) =
        (m.step ins regs).1 ∧
      unpackBits (Bits.cast hOut (evalNetlistOut lc.elabNet
        (Bits.cast hIn.symm (packBits ins)) (Bits.cast hReg.symm (packBits regs)))) =
        (m.step ins regs).2) ∧
    TraceEquiv (m.toSeqCircuit []) lc.toSeqCircuit hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG) :=
  wordSeq_traceEquiv_loweredNetlist_of_fraig m hwf hc hlow hIn hReg hOut hOutSz hNextSz hchk
    fuel steps hver

/-! ## 5. `CEC2` / `CecFrontDoor` / `CecFrontDoor19` (`AigerSeq` / `Aiger19` / `RMAP1`) Bridges -/

/-- Lift any `CEC2` acceptance (`∃ p', parseCecProb probBs = some p' ∧ MiterEquiv p'.toMiter`)
on `encodeCecProbOf (buildStepMiterProb g0 g1 rm)` to `TraceEquiv` between `m : WordModule` and
`g1 : AigerSeq`. -/
theorem wordSeq_traceEquiv_of_cecAccept {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g0 g1 : AigerSeq}
    (hc : compileWordToAigSeq m = some g0) (hg1 : g1.Wf)
    {rm : RMap} (hrm : rm.Wf g0.I g0.L g1.L)
    {p : CecProb} (hp : buildStepMiterProb g0 g1 rm = some p)
    {probSb : SizedBytes} (hsb : probSb.toList = encodeCecProbOf p)
    (hcec : ∃ p' : CecProb, parseCecProb probSb.toList = some p' ∧ MiterEquiv p'.toMiter) :
    ∃ (hIn : g1.I = In.sum) (hOut : g1.O = Out.sum) (hrm' : rm.Wf In.sum Reg.sum g1.L),
      TraceEquiv (m.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
        hIn hOut (rm.toRegCorr Reg.sum g1.L hrm').Rel := by
  obtain ⟨hg0, hI0, hL0, hO0, _, hcirc0⟩ := compileWordToAigSeq_sound m hwf hc
  have hpwf := buildStepMiterProb_wf hg0 hg1 hrm hp
  obtain ⟨p', hp', hmeq⟩ := hcec
  rw [hsb, parseCecProb_encodeCecProbOf hpwf, Option.some.injEq] at hp'
  subst hp'
  obtain ⟨hIeq, hOeq⟩ := buildStepMiterProb_io hp
  have hIn : g1.I = In.sum := hIeq.symm.trans hI0
  have hOut : g1.O = Out.sum := hOeq.symm.trans hO0
  have hrm' : rm.Wf In.sum Reg.sum g1.L := by rwa [hI0, hL0] at hrm
  have hte := aigPair_stepMiter_implies_traceEquiv hg0 hg1 hrm hp hIeq.symm hOeq.symm hmeq
  refine ⟨hIn, hOut, hrm', ?_⟩
  have hc0 := hcirc0 rm.piConsts
  cases g0
  dsimp only at hI0 hL0 hO0 hIn hOut hrm hte hc0 hIeq hOeq
  subst hI0 hL0 hO0
  exact traceEquiv_eq_left hc0 (fun _ _ h => h) hte

/-- `CecFrontDoor` combinational (`L = 0`) bridge: symbolically eliminates gold AIGER parsing via
`parseAigerSeq_encodeAigerSeq` and connects `m : WordCombModule` to raw impl AIGER bytes `aig1Bs`
(zero kernel parsing of `aig1Bs`!). -/
theorem wordComb_eq_parsedAig_of_fdAccept {In Out : List Nat}
    (m : WordCombModule In Out) (hwf : m.checkWf = true) {g0 : AigerSeq}
    (hc : compileWordToAigSeq m = some g0) (hO32 : Out.sum < 2 ^ 32)
    {aig1Bs : List UInt8}
    (hfd : ∃ (ga gb : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf ga.I ga.L gb.L),
      parseAigerSeq (encodeAigerSeq g0) = some ga ∧
      parseAigerSeq aig1Bs = some gb ∧
      parseRMap [] ga.I ga.L gb.L = some rm ∧
      buildStepMiterProb ga gb rm = some p ∧
      ga.I = gb.I ∧ ga.O = gb.O ∧
      ∃ (hIn : gb.I = ga.I) (hOut : gb.O = ga.O),
        TraceEquiv (ga.toSeqCircuit rm.piConsts) (gb.toSeqCircuit rm.piConsts)
          hIn hOut (rm.toRegCorr ga.L gb.L hrm).Rel) :
    ∃ g1 : AigerSeq, parseAigerSeq aig1Bs = some g1 ∧
      ∃ (hIn : g1.I = In.sum) (hOut : g1.O = Out.sum),
        g1.L = 0 →
        ∀ ins : BitVecs In,
          unpackBits (Bits.cast hOut (evalCombBits g1 (Bits.cast hIn.symm (packBits ins)))) =
            m.evalComb ins := by
  obtain ⟨hg0, hI0, hL0, hO0, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  have hparse0 := parseAigerSeq_encodeAigerSeq hg0 (by omega)
  obtain ⟨ga, g1, rm, _, hrm, hPa, hP1, hRm, _, hIeq, hOeq, hIn', hOut', hTe⟩ := hfd
  rw [hparse0, Option.some.injEq] at hPa
  subst hPa
  have hpiNil : rm.piConsts = [] := by
    unfold parseRMap at hRm
    simp only [List.isEmpty_nil, ↓reduceIte] at hRm
    split at hRm
    · simp only [Option.some.injEq] at hRm; subst hRm; rfl
    · cases hRm
  refine ⟨g1, hP1, hIeq.symm.trans hI0, hOeq.symm.trans hO0, fun hL1 ins => ?_⟩
  have hRel0 : (rm.toRegCorr g0.L g1.L hrm).Rel (Bits.zero g0.L) (Bits.zero g1.L) := by
    refine ⟨fun i => ?_, trivial⟩
    have := i.isLt; omega
  have hInitG0 : (g0.toSeqCircuit rm.piConsts).initOk (Bits.zero g0.L) := fun i => by
    have := i.isLt; simp only [hL0, List.sum_nil] at this; omega
  have hInitG1 : (g1.toSeqCircuit rm.piConsts).initOk (Bits.zero g1.L) := fun i => by
    have := i.isLt; omega
  have hAss0 : ∀ t, (g0.toSeqCircuit rm.piConsts).assume (Bits.cast hI0.symm (packBits ins))
      (Cec.Seq.stateAt (g0.toSeqCircuit rm.piConsts) (Bits.zero g0.L)
        (fun _ => Bits.cast hI0.symm (packBits ins)) t) := fun _ _ hc' => by
    rw [hpiNil] at hc'; cases hc'
  have hAss1 : ∀ t, (g1.toSeqCircuit rm.piConsts).assume
      (Bits.cast hIn'.symm (Bits.cast hI0.symm (packBits ins)))
      (Cec.Seq.stateAt (g1.toSeqCircuit rm.piConsts) (Bits.zero g1.L)
        (fun _ => Bits.cast hIn'.symm (Bits.cast hI0.symm (packBits ins))) t) := fun _ _ hc' => by
    rw [hpiNil] at hc'; cases hc'
  have h0 := hTe (Bits.zero g0.L) (Bits.zero g1.L) hInitG0 hInitG1 hRel0
    (fun _ => Bits.cast hI0.symm (packBits ins)) hAss0 hAss1 0
  simp only [Cec.Seq.runTrace_snd, Cec.Seq.stateAt_zero, AigerSeq.toSeqCircuit] at h0
  apply packBits_injective
  rw [packBits_unpackBits]
  have hCast : Bits.cast (hOeq.symm.trans hO0)
      (evalCombBits g1 (Bits.cast (hIeq.symm.trans hI0).symm (packBits ins))) =
      Bits.cast hO0 (Bits.cast hOut' (evalCombBits g1
        (Bits.cast hIn'.symm (Bits.cast hI0.symm (packBits ins))))) := by
    funext _; simp [Bits.cast, evalCombBits]
  rw [hCast]
  have h0' : Bits.cast hOut' (evalCombBits g1
      (Bits.cast hIn'.symm (Bits.cast hI0.symm (packBits ins)))) =
      (fun j : Fin g0.O => g0.evalLit (Bits.cast hI0.symm (packBits ins)) (Bits.zero g0.L)
        (g0.outs.getD j.val 0)) := h0
  rw [h0']
  obtain ⟨_, hL', hO', hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  have ho := (hev ins ()).2
  funext j
  have ho_j := congrFun ho (j.cast hO'.symm)
  simp only [Bits.cast, fin_cast_symm_self] at ho_j ⊢
  dsimp only [WordModule.evalComb, WordModule.step]
  change g0.evalLit (Bits.cast hI0.symm (packBits ins)) (Bits.zero g0.L)
      (g0.outs.getD j.val 0) = packBits (readHVecBv (m.evalEnv ins ()) m.outSlots Out 0) j
  rw [← ho_j]
  have hZ : Bits.zero g0.L = Bits.cast hL'.symm (packBits ()) := by
    funext i; have := i.isLt; simp only [hL0, List.sum_nil] at this; omega
  rw [hZ]
  simp only [Fin.val_cast]

/-- `CecFrontDoor` sequential (`RMAP1`) bridge: symbolically eliminates BOTH gold AIGER and
`RMAP1` parsing via `parseAigerSeq_encodeAigerSeq` + `parseRMap_encodeRMapFull` and delivers
`TraceEquiv` between `m : WordModule` and parsed impl AIGER bytes `aig1Bs`. -/
theorem wordSeq_traceEquiv_parsedAig_of_fdAccept {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g0 : AigerSeq}
    (hc : compileWordToAigSeq m = some g0) (hO32 : Out.sum < 2 ^ 32)
    {rm : RMap} {L1 : Nat} (hrmWf : rm.Wf In.sum Reg.sum L1)
    (hL1 : L1 < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32)
    {aig1Bs : List UInt8}
    (hfd : ∃ (ga gb : AigerSeq) (rm' : RMap) (p : CecProb) (hrm' : rm'.Wf ga.I ga.L gb.L),
      parseAigerSeq (encodeAigerSeq g0) = some ga ∧
      parseAigerSeq aig1Bs = some gb ∧
      parseRMap (encodeRMapFull rm) ga.I ga.L gb.L = some rm' ∧
      buildStepMiterProb ga gb rm' = some p ∧
      ga.I = gb.I ∧ ga.O = gb.O ∧
      ∃ (hIn : gb.I = ga.I) (hOut : gb.O = ga.O),
        TraceEquiv (ga.toSeqCircuit rm'.piConsts) (gb.toSeqCircuit rm'.piConsts)
          hIn hOut (rm'.toRegCorr ga.L gb.L hrm').Rel) :
    ∃ g1 : AigerSeq, parseAigerSeq aig1Bs = some g1 ∧
      ∃ (hL1eq : g1.L = L1) (hIn : g1.I = In.sum) (hOut : g1.O = Out.sum),
        TraceEquiv (m.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
          hIn hOut (rm.toRegCorr Reg.sum g1.L (hL1eq.symm ▸ hrmWf)).Rel := by
  obtain ⟨hg0, hI0, hL0, hO0, _, hcirc0⟩ := compileWordToAigSeq_sound m hwf hc
  have hparse0 := parseAigerSeq_encodeAigerSeq hg0 (by omega)
  obtain ⟨ga, g1, rm', _, hrm', hPa, hP1, hRm, _, hIeq, hOeq, hIn', hOut', hTe⟩ := hfd
  rw [hparse0, Option.some.injEq] at hPa
  subst hPa
  have hM := hg0.m_le; unfold AigerSeq.M at hM
  have hL1eq : g1.L = L1 := by
    have hrmEq := hRm
    unfold parseRMap at hrmEq
    have hne : (encodeRMapFull rm).isEmpty = false := by unfold encodeRMapFull u32sLE; rfl
    rw [hne] at hrmEq
    simp only [Bool.false_eq_true, ↓reduceIte] at hrmEq
    cases hrd : rd32List (encodeRMapFull rm) 4 0 #[] with
    | none => simp [hrd] at hrmEq
    | some _ =>
      simp only [hrd] at hrmEq
      split at hrmEq
      · next hcond =>
        have hround := parseRMap_encodeRMapFull hrmWf (by omega) (by omega) hL1 hNP
        unfold parseRMap at hround
        rw [hne] at hround
        simp only [Bool.false_eq_true, ↓reduceIte, hrd] at hround
        split at hround
        · next hc2 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond hc2
          exact hcond.1.2.symm.trans hc2.1.2
        · cases hround
      · cases hrmEq
  have hParseRm := parseRMap_encodeRMapFull (I0 := g0.I) (L0 := g0.L) (L1 := g1.L)
    (by rwa [hI0, hL0, hL1eq]) (by omega) (by omega) (by omega) hNP
  rw [hParseRm, Option.some.injEq] at hRm
  subst hRm
  refine ⟨g1, hP1, hL1eq, hIeq.symm.trans hI0, hOeq.symm.trans hO0, ?_⟩
  have hc0 := hcirc0 rm.piConsts
  cases g0
  dsimp only at hI0 hL0 hO0 hIeq hOeq hIn' hOut' hrm' hTe hc0
  subst hI0 hL0 hO0
  exact traceEquiv_eq_left hc0 (fun _ _ h => h) hTe

/-- `CecFrontDoor19` bridge (`Aiger19` + `ResetCompat` → `TraceEquiv` from reset): symbolically
eliminates `parseAiger19 (encodeAigerSeq g0)` and `parseRMap (encodeRMapFull rm)` and lifts via
`Aiger19.traceEquiv_from_reset` to `TraceEquiv` with NO initial-state correspondence hypothesis! -/
theorem wordSeq_traceEquiv_from_reset_of_fd19Accept {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g0 : AigerSeq}
    (hc : compileWordToAigSeq m = some g0) (hO32 : Out.sum < 2 ^ 32)
    {rm : RMap} {L1 : Nat} (hrmWf : rm.Wf In.sum Reg.sum L1)
    (hL1 : L1 < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32)
    {aig1Bs : List UInt8}
    (hfd19 : ∃ (h0 h1 : Aiger19) (rm' : RMap) (p : CecProb)
        (hrm' : rm'.Wf h0.base.I h0.base.L h1.base.L),
      parseAiger19 (encodeAigerSeq g0) = some h0 ∧
      parseAiger19 aig1Bs = some h1 ∧
      h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
      parseRMap (encodeRMapFull rm) h0.base.I h0.base.L h1.base.L = some rm' ∧
      ResetCompat h0.base h1.base rm' ∧
      buildStepMiterProb h0.base h1.base rm' = some p ∧
      h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
      ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
        TraceEquiv (h0.base.toSeqCircuit rm'.piConsts) (h1.base.toSeqCircuit rm'.piConsts)
          hIn hOut (rm'.toRegCorr h0.base.L h1.base.L hrm').Rel) :
    ∃ h1 : Aiger19, parseAiger19 aig1Bs = some h1 ∧ h1.cons.size = 0 ∧
      ResetCompat g0 h1.base rm ∧
      ∃ (hIn : h1.base.I = In.sum) (hOut : h1.base.O = Out.sum),
        TraceEquiv (m.toSeqCircuit rm.piConsts) (h1.base.toSeqCircuit rm.piConsts)
          hIn hOut (fun _ _ => True) := by
  obtain ⟨hg0, hI0, hL0, hO0, _, hcirc0⟩ := compileWordToAigSeq_sound m hwf hc
  have hparse19 := parseAiger19_encodeAigerSeq hg0 (by omega)
  obtain ⟨h0, h1, rm', _, hrm', hP0, hP1, _, hC1, hRm, hRst, _, hIeq, hOeq, hIn', hOut', hTe⟩ :=
    hfd19
  rw [hparse19, Option.some.injEq] at hP0
  subst hP0
  dsimp only [Aiger19.ofSeq] at hRm hRst hIeq hOeq hIn' hOut' hrm' hTe
  have hM := hg0.m_le; unfold AigerSeq.M at hM
  have hL1eq : h1.base.L = L1 := by
    have hrmEq := hRm
    unfold parseRMap at hrmEq
    have hne : (encodeRMapFull rm).isEmpty = false := by unfold encodeRMapFull u32sLE; rfl
    rw [hne] at hrmEq
    simp only [Bool.false_eq_true, ↓reduceIte] at hrmEq
    cases hrd : rd32List (encodeRMapFull rm) 4 0 #[] with
    | none => simp [hrd] at hrmEq
    | some _ =>
      simp only [hrd] at hrmEq
      split at hrmEq
      · next hcond =>
        have hround := parseRMap_encodeRMapFull hrmWf (by omega) (by omega) hL1 hNP
        unfold parseRMap at hround
        rw [hne] at hround
        simp only [Bool.false_eq_true, ↓reduceIte, hrd] at hround
        split at hround
        · next hc2 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond hc2
          exact hcond.1.2.symm.trans hc2.1.2
        · cases hround
      · cases hrmEq
  have hParseRm := parseRMap_encodeRMapFull (I0 := g0.I) (L0 := g0.L) (L1 := h1.base.L)
    (by rwa [hI0, hL0, hL1eq]) (by omega) (by omega) (by omega) hNP
  rw [hParseRm, Option.some.injEq] at hRm
  subst hRm
  have hTeRst := traceEquiv_from_reset hrm' hRst hTe
  refine ⟨h1, hP1, hC1, hRst, hIeq.symm.trans hI0, hOeq.symm.trans hO0, ?_⟩
  have hc0 := hcirc0 rm.piConsts
  cases g0
  dsimp only at hI0 hL0 hO0 hIeq hOeq hIn' hOut' hTeRst hc0
  subst hI0 hL0 hO0
  exact traceEquiv_eq_left hc0 (fun _ _ _ => trivial) hTeRst

/-! ## 6. `Arisca` (`SPEC_MITER` & Unsigned Multiplier) Bridges -/

private theorem boolListToNat_bits (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    (BitVec.ofNat xs.length (boolListToNat xs)).getLsbD i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    cases i with
    | zero =>
      simp only [boolListToNat, Nat.testBit_zero, List.getElem_cons_zero]
      cases b <;> simp
    | succ k =>
      simp only [boolListToNat, Nat.testBit_succ, List.getElem_cons_succ]
      have hdiv : (b.toNat + 2 * boolListToNat rest) / 2 = boolListToNat rest := by
        cases b <;> simp <;> omega
      rw [hdiv]
      have hk : k < rest.length := by simpa using hi
      have hrec := ih k hk
      rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and] at hrec
      exact hrec

private theorem boolList_eq_of_bv_eq {w : Nat} {xs ys : List Bool}
    (hx : xs.length = w) (hy : ys.length = w)
    (hbv : BitVec.ofNat w (boolListToNat xs) = BitVec.ofNat w (boolListToNat ys)) :
    xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi1 hi2
  have h1 := boolListToNat_bits xs i hi1
  have h2 := boolListToNat_bits ys i hi2
  rw [hx] at h1; rw [hy] at h2
  rw [← h1, ← h2, hbv]

/-- Well-formedness and output agreement of `buildAriscaMiterAiger`. -/
theorem buildAriscaMiterAiger_spec {g0 g1 gM : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hm : buildAriscaMiterAiger g0 g1 = some gM) :
    gM.Wf ∧ gM.L = 0 ∧ gM.I = g0.I ∧ g0.I = g1.I ∧ g0.L = 0 ∧ g1.L = 0 ∧
    g0.O = g1.O ∧ gM.O = g0.O + g0.O ∧
    (∀ iv : Nat → Bool, gM.evalComb iv = g0.evalComb iv ++ g1.evalComb iv) := by
  unfold buildAriscaMiterAiger at hm
  split at hm
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hI, hL0⟩, hL1⟩, hO⟩, hMax⟩
    simp only [Option.some.injEq] at hm
    subst hm
    have h32 : ∀ x : Nat, x ≤ g0.I + g0.A + g1.A → 2 * x + 1 < 2 ^ 32 := by
      intro x hx; unfold aigerMaxM at hMax; omega
    have hg0A : g0.toAig.A = g0.I := by simp [AigerSeq.toAig, hL0]
    have hg0N : g0.toAig.nodes.size = g0.A := hwf0.ands_sz
    have hwfM : ({
        I := g0.I, L := 0, O := g0.O + g1.O, A := g0.A + g1.A,
        latchNext := #[], latchReset := #[],
        outs := g0.outs ++ g1.outs.map (shiftLit g0.I g0.A),
        ands := g0.ands ++ g1.ands.map fun (r1, r0) =>
          let s1 := shiftLit g0.I g0.A r1
          let s0 := shiftLit g0.I g0.A r0
          if s1 > s0 then (s0, s1) else (s1, s0) } : AigerSeq).Wf := by
      refine ⟨by dsimp only [AigerSeq.M]; unfold aigerMaxM at hMax; omega, rfl, rfl,
        by simp [hwf0.outs_sz, hwf1.outs_sz], by simp [hwf0.ands_sz, hwf1.ands_sz],
        fun _ hi => by simp at hi, ?_, ?_⟩
      · intro j hj
        simp only [Array.size_append, Array.size_map, hwf0.outs_sz, hwf1.outs_sz] at hj
        by_cases hj0 : j < g0.O
        · have hj0' : j < g0.outs.size := by rw [hwf0.outs_sz]; exact hj0
          rw [Array.getElem_append_left hj0']
          have h := hwf0.outs_bd j hj0'
          simp only [AigerSeq.M] at h ⊢; omega
        · have hge : g0.outs.size ≤ j := by rw [hwf0.outs_sz]; omega
          have hj1 : j - g0.outs.size < g1.outs.size := by rw [hwf0.outs_sz, hwf1.outs_sz]; omega
          rw [Array.getElem_append_right hge, Array.getElem_map]
          have h := hwf1.outs_bd (j - g0.outs.size) hj1
          have hlsr : (g1.outs[j - g0.outs.size] >>> 1).toNat ≤ g1.M := by
            rw [u32_lsr1_toNat]; omega
          have hfit : 2 * ((g1.outs[j - g0.outs.size] >>> 1).toNat + g0.A) + 1 < 2 ^ 32 :=
            h32 _ (by unfold AigerSeq.M at hlsr; omega)
          have hnode := shiftLit_node g0.I g0.A g1.outs[j - g0.outs.size] hfit
          rw [u32_lsr1_toNat] at hnode
          have : (shiftLit g0.I g0.A g1.outs[j - g0.outs.size]).toNat / 2 ≤ g0.I + g0.A + g1.A := by
            rw [hnode]; unfold AigerSeq.M at hlsr; split <;> omega
          simp only [AigerSeq.M]; omega
      · intro j hj
        simp only [Array.size_append, Array.size_map, hwf0.ands_sz, hwf1.ands_sz] at hj
        by_cases hj0 : j < g0.A
        · have hj0' : j < g0.ands.size := by rw [hwf0.ands_sz]; exact hj0
          rw [Array.getElem_append_left hj0']
          simpa [hL0] using hwf0.ands_wf j hj0'
        · have hge : g0.ands.size ≤ j := by rw [hwf0.ands_sz]; omega
          have hj1 : j - g0.ands.size < g1.ands.size := by rw [hwf0.ands_sz, hwf1.ands_sz]; omega
          rw [Array.getElem_append_right hge, Array.getElem_map]
          have h := hwf1.ands_wf (j - g0.ands.size) hj1
          have hsz0 := hwf0.ands_sz
          have hfit1 : 2 * ((g1.ands[j - g0.ands.size].1 >>> 1).toNat + g0.A) + 1 < 2 ^ 32 :=
            h32 _ (by omega)
          have hfit2 : 2 * ((g1.ands[j - g0.ands.size].2 >>> 1).toNat + g0.A) + 1 < 2 ^ 32 :=
            h32 _ (by omega)
          have hn1 := shiftLit_node g0.I g0.A g1.ands[j - g0.ands.size].1 hfit1
          have hn2 := shiftLit_node g0.I g0.A g1.ands[j - g0.ands.size].2 hfit2
          dsimp only
          by_cases hgt : shiftLit g0.I g0.A g1.ands[j - g0.ands.size].1 >
              shiftLit g0.I g0.A g1.ands[j - g0.ands.size].2
          · simp only [hgt, ↓reduceIte, hn1, hn2]
            refine ⟨by split <;> omega, by split <;> omega, Nat.le_of_lt hgt⟩
          · simp only [hgt, ↓reduceIte, hn1, hn2]
            have hle' : (shiftLit g0.I g0.A g1.ands[j - g0.ands.size].1).toNat ≤
                (shiftLit g0.I g0.A g1.ands[j - g0.ands.size].2).toNat := by
              have hnot : ¬ (shiftLit g0.I g0.A g1.ands[j - g0.ands.size].2).toNat <
                  (shiftLit g0.I g0.A g1.ands[j - g0.ands.size].1).toNat := hgt
              omega
            refine ⟨by split <;> omega, by split <;> omega, hle'⟩
    refine ⟨hwfM, rfl, rfl, hI, hL0, hL1, hO, by dsimp only; omega, fun iv => ?_⟩
    let gM' : AigerSeq := {
      I := g0.I, L := 0, O := g0.O + g1.O, A := g0.A + g1.A,
      latchNext := #[], latchReset := #[],
      outs := g0.outs ++ g1.outs.map (shiftLit g0.I g0.A),
      ands := g0.ands ++ g1.ands.map fun (r1, r0) =>
        let s1 := shiftLit g0.I g0.A r1
        let s0 := shiftLit g0.I g0.A r0
        if s1 > s0 then (s0, s1) else (s1, s0) }
    change gM'.evalComb iv = g0.evalComb iv ++ g1.evalComb iv
    let ρM := AigerSeq.aigEnv (fun i : Fin gM'.I => iv i.val) (Bits.zero 0)
    have hρ0 : AigerSeq.aigEnv (fun i : Fin g0.I => iv i.val) (Bits.zero g0.L) = ρM := by
      funext n; unfold ρM AigerSeq.aigEnv
      dsimp only [gM']
      by_cases h1 : 1 ≤ n ∧ n ≤ g0.I
      · simp only [h1.1, h1.2, and_self, ↓reduceDIte]
      · have hl0 : ¬ (g0.I + 1 ≤ n ∧ n ≤ g0.I + g0.L) := by omega
        have hlM : ¬ (g0.I + 1 ≤ n ∧ n ≤ g0.I + 0) := by omega
        simp only [h1, hl0, hlM, ↓reduceDIte]
    have hρ1 : AigerSeq.aigEnv (fun i : Fin g1.I => iv i.val) (Bits.zero g1.L) = ρM := by
      funext n; unfold ρM AigerSeq.aigEnv
      dsimp only [gM']
      by_cases h1 : 1 ≤ n ∧ n ≤ g1.I
      · have h1' : 1 ≤ n ∧ n ≤ g0.I := by omega
        simp only [h1.1, h1.2, h1'.2, and_self, ↓reduceDIte]
      · have h1' : ¬ (1 ≤ n ∧ n ≤ g0.I) := by omega
        have hl1 : ¬ (g1.I + 1 ≤ n ∧ n ≤ g1.I + g1.L) := by omega
        have hlM : ¬ (g0.I + 1 ≤ n ∧ n ≤ g0.I + 0) := by omega
        simp only [h1, h1', hl1, hlM, ↓reduceDIte]
    have hext0 : g0.toAig ≤ gM'.toAig := by
      refine ⟨by dsimp only [AigerSeq.toAig, gM']; omega,
        by dsimp only [AigerSeq.toAig, gM']; simp only [Array.size_append]; omega, fun i hi => ?_⟩
      have hi0 : i < g0.ands.size := hi
      have hi' : i < gM'.toAig.nodes.size := by
        dsimp only [AigerSeq.toAig, gM']; simp only [Array.size_append]; omega
      rw [Array.getElem?_eq_getElem hi']
      simp only [AigerSeq.toAig, gM', Array.getElem_append_left hi0]
    have hevRight : ∀ n < g1.I + 1 + g1.A,
        gM'.toAig.evalNode ρM (if n ≤ g0.I then n else n + g0.A) = g1.toAig.evalNode ρM n := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn
        by_cases h0 : n = 0
        · subst h0; simp only [Nat.zero_le, ↓reduceIte, Aig.evalNode_zero]
        · by_cases hpi : n ≤ g0.I
          · simp only [hpi, ↓reduceIte]
            rw [Aig.evalNode_atom gM'.toAig ρM (by omega) (by simp [AigerSeq.toAig, gM']; omega),
              Aig.evalNode_atom g1.toAig ρM (by omega) (by simp [AigerSeq.toAig, hL1]; omega)]
          · simp only [hpi, ↓reduceIte]
            let idx := n - (g0.I + 1)
            have hidx : idx < g1.ands.size := by rw [hwf1.ands_sz]; omega
            have hn_eq : n = g1.toAig.A + 1 + idx := by simp [AigerSeq.toAig, hL1]; omega
            have hshift_eq : n + g0.A = gM'.toAig.A + 1 + (g0.A + idx) := by
              simp [AigerSeq.toAig, gM']; omega
            have hgateIdx : g0.A + idx < gM'.toAig.nodes.size := by
              simp [AigerSeq.toAig, gM', hwf0.ands_sz, hwf1.ands_sz]; omega
            rw [hshift_eq, Aig.evalNode_gate (AigerSeq.toAig_wf hwfM) ρM hgateIdx]
            conv => rhs; rw [hn_eq, Aig.evalNode_gate (AigerSeq.toAig_wf hwf1) ρM hidx]
            have hge0 : g0.ands.size ≤ g0.A + idx := by rw [hwf0.ands_sz]; omega
            have hsub0 : g0.A + idx - g0.ands.size = idx := by rw [hwf0.ands_sz]; omega
            have hnd : gM'.toAig.nodes[g0.A + idx]'hgateIdx =
                let s1 := shiftLit g0.I g0.A (g1.ands[idx]'hidx).1
                let s0 := shiftLit g0.I g0.A (g1.ands[idx]'hidx).2
                if s1 > s0 then (s0, s1) else (s1, s0) := by
              simp only [AigerSeq.toAig, gM', Array.getElem_append_right hge0, Array.getElem_map,
                hsub0]
            rw [hnd]
            have hfan := hwf1.ands_wf idx hidx
            rw [hL1] at hfan
            have hlt1 : ((g1.ands[idx]'hidx).1 >>> 1).toNat < n := by omega
            have hlt2 : ((g1.ands[idx]'hidx).2 >>> 1).toNat < n := by omega
            have hlit : ∀ l : UInt32, (l >>> 1).toNat < n →
                gM'.toAig.evalLit ρM (shiftLit g0.I g0.A l) = g1.toAig.evalLit ρM l := by
              intro l hl
              have hfit : 2 * ((l >>> 1).toNat + g0.A) + 1 < 2 ^ 32 := h32 _ (by omega)
              simp only [Aig.evalLit, shiftLit_node g0.I g0.A l hfit, shiftLit_pol g0.I g0.A l hfit]
              rw [ih _ hl (by omega)]
            dsimp only
            split
            · dsimp only [Prod.fst, Prod.snd]
              rw [hlit _ hlt2, hlit _ hlt1, Bool.and_comm]; rfl
            · dsimp only [Prod.fst, Prod.snd]
              rw [hlit _ hlt1, hlit _ hlt2]; rfl
    apply List.ext_getElem (by simp [AigerSeq.evalComb, gM'])
    intro j hj1 _
    by_cases hj0 : j < g0.O
    · have hj0' : j < (g0.evalComb iv).length := by simp [AigerSeq.evalComb, hj0]
      rw [List.getElem_append_left hj0']
      simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit]
      have hj0s : j < g0.outs.size := by rw [hwf0.outs_sz]; exact hj0
      have hgetM : gM'.outs.getD j 0 = g0.outs[j] := by
        have hjM : j < gM'.outs.size := by simp [gM', hwf0.outs_sz, hwf1.outs_sz]; omega
        simp [gM', Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjM,
          Array.getElem_append_left hj0s]
      have hget0 : g0.outs.getD j 0 = g0.outs[j] := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj0s]
      rw [hgetM, hget0, hρ0]
      have hbd0 := hwf0.outs_bd j hj0s
      have hlsr0 : (g0.outs[j] >>> 1).toNat < g0.toAig.A + 1 + g0.toAig.nodes.size := by
        rw [u32_lsr1_toNat, hg0A, hg0N]; unfold AigerSeq.M at hbd0; omega
      exact Aig.evalLit_extend_node hext0 hlsr0
    · have hge : (g0.evalComb iv).length ≤ j := by simp [AigerSeq.evalComb]; omega
      rw [List.getElem_append_right hge]
      simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit, List.length_ofFn]
      have hj1s : j - g0.O < g1.outs.size := by
        simp only [AigerSeq.evalComb, gM', List.length_ofFn] at hj1; rw [hwf1.outs_sz]; omega
      have hgetM : gM'.outs.getD j 0 = shiftLit g0.I g0.A g1.outs[j - g0.O] := by
        have hjM : j < gM'.outs.size := by
          simp only [AigerSeq.evalComb, gM', List.length_ofFn] at hj1
          simp [gM', hwf0.outs_sz, hwf1.outs_sz]; omega
        have hgeS : g0.outs.size ≤ j := by rw [hwf0.outs_sz]; omega
        simp [gM', Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjM,
          Array.getElem_append_right hgeS, hwf0.outs_sz]
      have hget1 : g1.outs.getD (j - g0.O) 0 = g1.outs[j - g0.O] := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj1s]
      rw [hgetM, hget1, hρ1]
      have hbd1 := hwf1.outs_bd (j - g0.O) hj1s
      have hlsr1 : (g1.outs[j - g0.O] >>> 1).toNat < g1.I + 1 + g1.A := by
        rw [u32_lsr1_toNat]; unfold AigerSeq.M at hbd1; omega
      have hfit : 2 * ((g1.outs[j - g0.O] >>> 1).toNat + g0.A) + 1 < 2 ^ 32 := h32 _ (by omega)
      simp only [Aig.evalLit, shiftLit_node g0.I g0.A _ hfit, shiftLit_pol g0.I g0.A _ hfit]
      rw [hevRight _ hlsr1]
  · cases hm

/-- `Arisca` `SPEC_MITER` (`spec = 2#32`) bridge for arbitrary combinational `WordCombModule` specs
(including signed, unsigned, and mixed-width multipliers up to 128 bits): symbolically eliminates
`Arisca.parseAig` via `arisca_parseAig_encodeAigerSeq`! -/
theorem wordComb_eq_of_ariscaMiter {In : List Nat} {w : Nat}
    (m : WordCombModule In [w]) (hwf : m.checkWf = true) (hw : w ≤ 128)
    {g0 g1 gM : AigerSeq}
    (hc : compileWordToAigSeq m = some g0) (hg1 : g1.Wf)
    (hm : buildAriscaMiterAiger g0 g1 = some gM)
    (har : ∃ ga : Arisca.Aig,
      Arisca.parseAig ((encodeAigerSeq gM).map UInt8.toNat) = some ga ∧
      ariscaCircuitProp 2#32 ga) :
    ∃ (hI : g1.I = In.sum) (hO : g1.O = w),
      ∀ ins : BitVecs In,
        unpackBits (Bits.cast hO (evalCombBits g1 (Bits.cast hI.symm (packBits ins)))) =
          m.evalComb ins := by
  obtain ⟨hg0, hI0, hL0, hO0, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  obtain ⟨hwfM, hLM, _, hI01, _, _, hO01, hOM, hCombM⟩ :=
    buildAriscaMiterAiger_spec hg0 hg1 hm
  have hO0w : g0.O = w := by simpa using hO0
  have hO1w : g1.O = w := hO01.symm.trans hO0w
  have hI1 : g1.I = In.sum := hI01.symm.trans hI0
  obtain ⟨ga, hPa, hProp⟩ := har
  have hO32 : gM.O < 2 ^ 32 := by omega
  have hparse := arisca_parseAig_encodeAigerSeq hwfM hLM hO32
  rw [hparse, Option.some.injEq] at hPa
  subst hPa
  simp only [ariscaCircuitProp, ↓reduceIte] at hProp
  have hOutsLen : gM.toArisca.outs.length = w + w := by
    simp [AigerSeq.toArisca, hwfM.outs_sz, hOM, hO0w]
  have hHalf : gM.toArisca.outs.length / 2 = w := by rw [hOutsLen]; omega
  obtain ⟨hI', hL', _, hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  refine ⟨hI1, hO1w, fun ins => ?_⟩
  let iv : Nat → Bool := fun k =>
    if hk : k < In.sum then packBits ins ⟨k, hk⟩ else false
  have hSliceEq := hProp.2.2.2 iv
  rw [hHalf, toArisca_outSlice gM hwfM hLM iv 0 w, toArisca_outSlice gM hwfM hLM iv w w,
    hCombM iv] at hSliceEq
  have hLen0 : (g0.evalComb iv).length = w := by simp [AigerSeq.evalComb, hO0w]
  have hLen1 : (g1.evalComb iv).length = w := by simp [AigerSeq.evalComb, hO1w]
  have hTake0 : ((g0.evalComb iv ++ g1.evalComb iv).drop 0).take w = g0.evalComb iv := by
    rw [List.drop_zero, ← hLen0, List.take_left]
  have hTake1 : ((g0.evalComb iv ++ g1.evalComb iv).drop w).take w = g1.evalComb iv := by
    have hdrop : (g0.evalComb iv ++ g1.evalComb iv).drop w = g1.evalComb iv := by
      rw [← hLen0, List.drop_left]
    rw [hdrop, ← hLen1, List.take_length]
  rw [hTake0, hTake1] at hSliceEq
  have hListEq : g0.evalComb iv = g1.evalComb iv :=
    boolList_eq_of_bv_eq hLen0 hLen1 hSliceEq
  apply packBits_injective
  rw [packBits_unpackBits]
  funext j
  have hjw : j.val < w := by simpa using j.isLt
  have hbitEq := congrArg (fun xs : List Bool => xs.getD j.val false) hListEq
  have h1 := evalComb_getD_eq_evalCombBits g1 (Bits.cast hI1.symm (packBits ins)) ⟨j.val, by omega⟩
  have h0 := evalComb_getD_eq_evalCombBits g0 (Bits.cast hI'.symm (packBits ins)) ⟨j.val, by omega⟩
  have hiv1 : (fun k => if hk : k < g1.I then Bits.cast hI1.symm (packBits ins) ⟨k, hk⟩
      else false) = iv := by
    funext k; dsimp only [iv, Bits.cast]
    by_cases hk : k < In.sum
    · have hk1 : k < g1.I := by omega
      simp [hk, hk1]
    · have hk1 : ¬ k < g1.I := by omega
      simp [hk, hk1]
  have hiv0 : (fun k => if hk : k < g0.I then Bits.cast hI'.symm (packBits ins) ⟨k, hk⟩
      else false) = iv := by
    funext k; dsimp only [iv, Bits.cast]
    by_cases hk : k < In.sum
    · have hk0 : k < g0.I := by omega
      simp [hk, hk0]
    · have hk0 : ¬ k < g0.I := by omega
      simp [hk, hk0]
  rw [hiv1] at h1; rw [hiv0] at h0
  have ho_j := congrFun (hev ins ()).2 ⟨j.val, by omega⟩
  have hZ0 : Bits.zero g0.L = Bits.cast hL'.symm (packBits ()) := by
    funext i; have := i.isLt; simp only [hL0, List.sum_nil] at this; omega
  have hEval0 : evalCombBits g0 (Bits.cast hI'.symm (packBits ins)) ⟨j.val, by omega⟩ =
      packBits (m.evalComb ins) j := by
    unfold evalCombBits; rw [hZ0, ho_j]
    simp only [Bits.cast, WordModule.evalComb]; congr 1
  simp only [Bits.cast]
  change evalCombBits g1 (Bits.cast hI1.symm (packBits ins)) (j.cast hO1w.symm) =
    packBits (m.evalComb ins) j
  have hFin1' : j.cast hO1w.symm = ⟨j.val, by omega⟩ := by ext; rfl
  rw [hFin1', ← h1, ← hbitEq, h0, hEval0]

private theorem inWordL_false_range' (n : Nat) (iv : Nat → Bool) (off : Nat) :
    ∀ (k s : Nat),
      Arisca.inWordL false n iv off (List.range' s k) =
        ((2 ^ s : Nat) : Int) * ((bitsToNat k fun i : Fin k => iv (off + s + i.val) : Nat) : Int)
  | 0, _ => by simp [List.range', Arisca.inWordL, bitsToNat]
  | k + 1, s => by
    rw [List.range'_succ, Arisca.inWordL, inWordL_false_range' n iv off k (s + 1)]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, bitsToNat, Nat.add_zero]
    have hfun : (fun i : Fin k => iv (off + (s + 1) + i.val)) =
        (fun i : Fin k => iv (off + s + (i.val + 1))) := by
      funext _; congr 1; omega
    rw [hfun, Nat.pow_succ]
    by_cases hb : iv (off + s) = true
    · simp only [hb, Bool.toNat_true, ↓reduceIte]
      push_cast
      rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
    · have hbf : iv (off + s) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.toNat_false, Bool.false_eq_true, ↓reduceIte]
      push_cast
      simp [Int.mul_assoc]

private theorem inWord_false_bv {w : Nat} (iv : Nat → Bool) (off : Nat) (v : BitVec w)
    (h : ∀ j < w, iv (off + j) = v.getLsbD j) :
    Arisca.inWord false w iv off = (v.toNat : Int) := by
  unfold Arisca.inWord
  rw [List.range_eq_range', inWordL_false_range' w iv off w 0]
  have hfun : (fun i : Fin w => iv (off + 0 + i.val)) = (fun i : Fin w => v.getLsbD i.val) := by
    funext i; rw [Nat.add_zero]; exact h i.val i.isLt
  rw [hfun, bitsToNat_getLsbD]
  simp

/-- Direct `Arisca` unsigned-multiplier (`spec = 0#32`) bridge (zero miter needed!):
proves that any combinational `AigerSeq` certified with `ariscaCircuitProp 0#32 g.toArisca`
computes exact `BitVec` unsigned multiplication `(a.setWidth outW * b.setWidth outW, ())`. -/
theorem wordMul_eq_of_ariscaUnsigned {w outW : Nat} {g : AigerSeq}
    (hwf : g.Wf) (hL : g.L = 0) (hI : g.I = w + w) (hO : g.O = outW)
    (har : ariscaCircuitProp 0#32 g.toArisca) :
    ∀ (a b : BitVec w),
      unpackBits (ws := [outW]) (Bits.cast hO
        (evalCombBits g (Bits.cast (by simp [hI]) (packBits (ws := [w, w]) (a, b, ()))))) =
        (a.setWidth outW * b.setWidth outW, ()) := by
  have hne2 : (0#32 : BitVec 32) ≠ 2#32 := by decide
  simp only [ariscaCircuitProp, hne2, ↓reduceIte] at har
  intro a b
  let iv : Nat → Bool := fun k =>
    if hk : k < w + w then packBits (ws := [w, w]) (a, b, ()) ⟨k, by simp [hk]⟩ else false
  have hWord := har.2 iv
  have hOutsLen : g.toArisca.outs.length = outW := by
    simp [AigerSeq.toArisca, hwf.outs_sz, hO]
  have hIHalf : g.toArisca.I / 2 = w := by simp [AigerSeq.toArisca, hI]; omega
  rw [toArisca_outWord g hwf hL iv, hOutsLen, hIHalf] at hWord
  have hne1 : decide ((0#32 : BitVec 32) = 1#32) = false := by decide
  rw [hne1] at hWord
  have hinA : Arisca.inWord false w iv 0 = (a.toNat : Int) :=
    inWord_false_bv iv 0 a fun j hj => by
      dsimp only [iv]
      simp [show j < w + w by omega, packBits, hj]
  have hinB : Arisca.inWord false w iv w = (b.toNat : Int) :=
    inWord_false_bv iv w b fun j hj => by
      dsimp only [iv]
      simp [show w + j < w + w by omega, packBits, show ¬ (w + j < w) by omega, hj]
  rw [hinA, hinB] at hWord
  have hofInt : ∀ x : BitVec w, BitVec.ofInt outW (x.toNat : Int) = x.setWidth outW := by
    intro x
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, ← Int.natCast_emod, Int.toNat_natCast]
  rw [hofInt a, hofInt b] at hWord
  apply packBits_injective
  rw [packBits_unpackBits]
  funext j
  have hjo : j.val < outW := by simpa using j.isLt
  have h1 := evalComb_getD_eq_evalCombBits g
    (Bits.cast (by simp [hI]) (packBits (ws := [w, w]) (a, b, ()))) ⟨j.val, by omega⟩
  have hivEq : (fun k => if hk : k < g.I then
      Bits.cast (by simp [hI]) (packBits (ws := [w, w]) (a, b, ())) ⟨k, hk⟩ else false) = iv := by
    funext k; dsimp only [iv, Bits.cast]
    by_cases hk : k < w + w
    · have hk' : k < g.I := by omega
      simp only [hk, hk', ↓reduceDIte]
      congr 1
    · have hk' : ¬ k < g.I := by omega
      simp only [hk, hk', ↓reduceDIte]
  rw [hivEq] at h1
  have hlenC : (g.evalComb iv).length = outW := by simp [AigerSeq.evalComb, hO]
  have hbit := boolListToNat_bits (g.evalComb iv) j.val (by omega)
  have hbitEq :
      (BitVec.ofNat (g.evalComb iv).length (boolListToNat (g.evalComb iv))).getLsbD j.val =
      (a.setWidth outW * b.setWidth outW).getLsbD j.val := by
    rw [← hWord, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, hlenC]
  have hget : (g.evalComb iv).getD j.val false = (g.evalComb iv)[j.val]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  change evalCombBits g (Bits.cast (by simp [hI]) (packBits (ws := [w, w]) (a, b, ())))
      ⟨j.val, by omega⟩ =
    packBits (ws := [outW]) (a.setWidth outW * b.setWidth outW, ()) j
  rw [← h1, hget, ← hbit, hbitEq]
  simp only [packBits, hjo, ↓reduceDIte]

end

end LeanQbe.T.Examples.Quartz.Backend
