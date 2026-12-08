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
import LeanQbe.T.Examples.Cec.Seq.AigGrind
import LeanQbe.T.Examples.Quartz.Grind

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
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind LeanQbe.T.Examples.Quartz.Grind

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
  rcases optGold with _ | gold; · cases h
  rcases resLow with _ | ⟨aig, nx, outs⟩; · cases h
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
  rcases optGold with _ | gold; · cases h
  rcases resLow with _ | ⟨aig, nx, outs⟩; · cases h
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
  rcases optG19 with _ | g19
  · simp at h
  · cases hp : mkProb g19 inv <;> simp only [hp, Bool.and_eq_true, Bool.and_false] at h
    · cases h
    · exact ⟨g19, _, rfl, h.1, hp, h.2⟩

private theorem checkAigWfList_sound (nPi : Nat) :
    ∀ (idx : Nat) (gs : List (UInt32 × UInt32)),
      checkAigWfList nPi idx gs = true →
      ∀ k (hk : k < gs.length),
        (gs[k].1 >>> 1).toNat < nPi + 1 + (idx + k) ∧
        (gs[k].2 >>> 1).toNat < nPi + 1 + (idx + k)
  | _, [], _, _, hk => nomatch hk
  | _, _ :: _, h, 0, _ => by
    simp only [checkAigWfList, Bool.and_eq_true, decide_eq_true_eq] at h; simpa using h.1
  | idx, _ :: rest, h, k + 1, hk => by
    simp only [checkAigWfList, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using
      checkAigWfList_sound nPi (idx + 1) rest h.2 k (Nat.lt_of_succ_lt_succ hk)

theorem aigWf_of_checkAigWf {g : Aig} (h : checkAigWf g = true) : g.Wf := fun i hi => by
  simpa only [Nat.zero_add, ← Array.getElem_toList] using
    checkAigWfList_sound g.A 0 g.nodes.toList h i (by simpa using hi)

private theorem shiftLit_node (nPi shift : Nat) (l : UInt32)
    (hfit : 2 * ((l >>> 1).toNat + shift) + 1 < 2 ^ 32) :
    ((shiftLit nPi shift l) >>> 1).toNat =
      if (l >>> 1).toNat ≤ nPi then (l >>> 1).toNat else (l >>> 1).toNat + shift := by
  have hb := AigGrind.u32_and1_lt2 l
  unfold shiftLit; split
  · rfl
  · exact AigGrind.u32_ofNat_two_mul_add_bit_lsr1 _ _ hb (by omega)

private theorem shiftLit_pol (nPi shift : Nat) (l : UInt32)
    (hfit : 2 * ((l >>> 1).toNat + shift) + 1 < 2 ^ 32) :
    ((shiftLit nPi shift l) &&& 1) = (l &&& 1) := by
  have hb := AigGrind.u32_and1_lt2 l
  unfold shiftLit; split
  · rfl
  · exact AigGrind.u32_ofNat_two_mul_add_bit_and1 _ l (by omega)

private theorem shiftedMerge_props {g0 g1 : Aig}
    (mkGate : UInt32 × UInt32 → UInt32 × UInt32)
    (hgate : ∀ p,
      let s1 := shiftLit g0.A g0.nodes.size p.1
      let s2 := shiftLit g0.A g0.nodes.size p.2
      mkGate p = (s1, s2) ∨ mkGate p = (s2, s1))
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hA : g0.A = g1.A)
    (h32 : 2 * (g0.A + g0.nodes.size + g1.nodes.size) + 1 < 2 ^ 32) :
    let gM : Aig := { A := g0.A, nodes := g0.nodes ++ g1.nodes.map mkGate }
    g0 ≤ gM ∧ gM.Wf ∧
    (∀ (ρ : Nat → Bool) {l : UInt32}, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size →
      gM.evalLit ρ (shiftLit g0.A g0.nodes.size l) = g1.evalLit ρ l) := by
  intro gM
  have hext : g0 ≤ gM := ⟨rfl, by simp [gM], fun i hi => by
    rw [Array.getElem?_eq_getElem (by simp [gM]; omega)]
    simp [gM, Array.getElem_append_left hi]⟩
  have hwfM : gM.Wf := fun i hi => by
    simp only [gM, Array.size_append, Array.size_map] at hi
    by_cases hlt : i < g0.nodes.size
    · simpa only [gM, Array.getElem_append_left hlt] using hwf0 i hlt
    · have hge := Nat.le_of_not_lt hlt
      have hk : i - g0.nodes.size < g1.nodes.size := by omega
      simp only [gM, Array.getElem_append_right hge, Array.getElem_map]
      have hfan := hwf1 (i - g0.nodes.size) hk
      have hn1 := shiftLit_node g0.A g0.nodes.size g1.nodes[i - g0.nodes.size].1 (by omega)
      have hn2 := shiftLit_node g0.A g0.nodes.size g1.nodes[i - g0.nodes.size].2 (by omega)
      rcases hgate g1.nodes[i - g0.nodes.size] with hmk | hmk <;>
        (rw [hmk]; dsimp only; rw [hn1, hn2]; constructor <;> split <;> omega)
  have hevNode : ∀ (ρ : Nat → Bool) (n : Nat), n < g1.A + 1 + g1.nodes.size →
      gM.evalNode ρ (if n ≤ g0.A then n else n + g0.nodes.size) = g1.evalNode ρ n := by
    intro ρ n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases h0 : n = 0
      · subst h0; simp [Aig.evalNode_zero]
      · by_cases hpi : n ≤ g0.A
        · simp only [hpi, ↓reduceIte]
          rw [Aig.evalNode_atom gM ρ (by omega) hpi, Aig.evalNode_atom g1 ρ (by omega) (by omega)]
        · simp only [hpi, ↓reduceIte]
          let idx := n - (g0.A + 1)
          have hidx : idx < g1.nodes.size := by omega
          have hgateIdx : g0.nodes.size + idx < gM.nodes.size := by simp [gM]; omega
          rw [show n + g0.nodes.size = gM.A + 1 + (g0.nodes.size + idx) by dsimp [gM]; omega,
            Aig.evalNode_gate hwfM ρ hgateIdx]
          conv => rhs; rw [show n = g1.A + 1 + idx by omega, Aig.evalNode_gate hwf1 ρ hidx]
          have hfan := hwf1 idx hidx
          have hlit : ∀ l : UInt32, (l >>> 1).toNat < n →
              gM.evalLit ρ (shiftLit g0.A g0.nodes.size l) = g1.evalLit ρ l := fun l hl => by
            simp only [Aig.evalLit, shiftLit_node g0.A g0.nodes.size l (by omega),
              shiftLit_pol g0.A g0.nodes.size l (by omega), ih _ hl (by omega)]
          have hnd : gM.nodes[g0.nodes.size + idx]'hgateIdx = mkGate (g1.nodes[idx]'hidx) := by
            simp [gM, Array.getElem_append_right (Nat.le_add_right _ _)]
          rw [hnd]
          rcases hgate (g1.nodes[idx]'hidx) with hmk | hmk <;>
            (rw [hmk]; dsimp only; rw [hlit _ (by omega), hlit _ (by omega)])
          exact Bool.and_comm _ _
  refine ⟨hext, hwfM, fun ρ {l} hl => ?_⟩
  simp only [Aig.evalLit, shiftLit_node g0.A g0.nodes.size l (by omega),
    shiftLit_pol g0.A g0.nodes.size l (by omega), hevNode ρ _ hl]

theorem mergeMiterAig_wf {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes) :
    (mergeMiterAig g0 g1).Wf :=
  (shiftedMerge_props _ (fun _ => .inl rfl) hwf0 hwf1 hA
    (by unfold cecMaxNodes at hbd; omega)).2.1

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
    simp only [mergeMiterProb, List.mem_iff_getElem, List.length_zip, List.length_map, hlen,
      Nat.min_self] at hq
    rcases hq with ⟨k, hk, rfl⟩
    have h0 := ho0 outs0[k] (List.getElem_mem (by omega))
    have h1 := ho1 outs1[k] (List.getElem_mem (by omega))
    unfold cecMaxNodes at hbd
    simp only [mergeMiterProb, mergeMiterAig, Array.size_append, Array.size_map, List.getElem_zip,
      List.getElem_map, shiftLit_node g0.A g0.nodes.size outs1[k] (by omega)]
    exact ⟨by omega, by split <;> omega⟩

theorem mergeMiterAig_evalLit_right {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (ρ : Nat → Bool) {l : UInt32} (hl : (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) :
    (mergeMiterAig g0 g1).evalLit ρ (shiftLit g0.A g0.nodes.size l) = g1.evalLit ρ l :=
  (shiftedMerge_props _ (fun _ => .inl rfl) hwf0 hwf1 hA
    (by unfold cecMaxNodes at hbd; omega)).2.2 ρ hl

theorem mergeMiter_equiv {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hA : g0.A = g1.A)
    (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (hlen : outs0.length = outs1.length)
    (ho0 : ∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (ho1 : ∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size)
    (hm : MiterEquiv (mergeMiterProb g0 outs0 g1 outs1).toMiter) :
    ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
      g0.evalLit ρ outs0[i] = g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) := by
  obtain ⟨hext, _, hevR⟩ := shiftedMerge_props
    (fun gate => (shiftLit g0.A g0.nodes.size gate.1, shiftLit g0.A g0.nodes.size gate.2))
    (fun _ => .inl rfl) hwf0 hwf1 hA (by unfold cecMaxNodes at hbd; omega)
  intro ρ i hi
  have hi1 : i < outs1.length := hlen ▸ hi
  have heq := hm ρ (outs0[i], shiftLit g0.A g0.nodes.size outs1[i]) <| by
    simp only [mergeMiterProb, CecProb.toMiter, List.mem_iff_getElem]
    exact ⟨i, by simp [List.length_zip, hlen, hi1], by simp [List.getElem_zip]⟩
  dsimp only [mergeMiterProb, CecProb.toMiter] at heq
  unfold mergeMiterAig at heq
  rwa [Aig.evalLit_extend_node (ρ := ρ) hext (ho0 _ (List.getElem_mem hi)),
    hevR ρ (ho1 _ (List.getElem_mem hi1))] at heq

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
  funext n; unfold encodeEnv AigerSeq.aigEnv; grind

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

private theorem aigEnv_cast_eq {I1 L1 I2 L2 : Nat}
    (hI : I1 = I2) (hL : L1 = L2) (inp : Bits I2) (st : Bits L2) :
    AigerSeq.aigEnv (Bits.cast hI.symm inp) (Bits.cast hL.symm st) = AigerSeq.aigEnv inp st := by
  subst hI hL; rfl

private theorem bits_eq_of_zero {L : Nat} (hL : L = 0) (a b : Bits L) : a = b := by
  subst hL; funext i; exact i.elim0

private theorem aigEnv_zero_reg {I1 L1 I2 L2 : Nat}
    (hI : I1 = I2) (hL1 : L1 = 0) (hL2 : L2 = 0)
    (inp : Bits I2) (st1 : Bits L1) (st2 : Bits L2) :
    AigerSeq.aigEnv (Bits.cast hI.symm inp) st1 = AigerSeq.aigEnv inp st2 := by
  subst hI hL1 hL2; rw [bits_eq_of_zero rfl st1 st2]; rfl

private theorem regCorr_cast_both {I1 I2 L1 L1' L2 L2' : Nat} {rm : RMap}
    (hL1 : L1 = L1') (hL2 : L2 = L2')
    {hrm : rm.Wf I1 L1 L2} {hrm' : rm.Wf I2 L1' L2'}
    {sG : Bits L1} {sI : Bits L2}
    (h : (rm.toRegCorr L1' L2' hrm').Rel (Bits.cast hL1 sG) (Bits.cast hL2 sI)) :
    (rm.toRegCorr L1 L2 hrm).Rel sG sI := by
  subst hL1 hL2; exact h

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
  have heq := mergeMiter_equiv hw1 hw2 hA hbd hlen ho1 ho2
    (verifyCecFraig_sound (mergeMiterProb_wf hw1 hw2 hA hbd hne hle hlen ho1 ho2) hver)
  obtain ⟨hg1, _, hL1, hO1, _, _⟩ := compileWordToAigSeq_sound m1 hwf1 hc1
  obtain ⟨hg2, _, hL2, hO2, _, _⟩ := compileWordToAigSeq_sound m2 hwf2 hc2
  obtain ⟨hI1', hL1', hO1', hev1⟩ := compileWordToAigSeq_eval_eq m1 hwf1 hc1
  obtain ⟨hI2', hL2', hO2', hev2⟩ := compileWordToAigSeq_eval_eq m2 hwf2 hc2
  intro ins; apply packBits_injective; funext j
  have ho1' := congrFun (hev1 ins ()).2 (j.cast hO1'.symm)
  have ho2' := congrFun (hev2 ins ()).2 (j.cast hO2'.symm)
  have hj1 : j.val < g1.outs.size := by rw [hg1.outs_sz, hO1]; exact j.isLt
  have hj2 : j.val < g2.outs.size := by rw [hg2.outs_sz, hO2]; exact j.isLt
  have hmbit := heq (AigerSeq.aigEnv (packBits ins) (Bits.zero 0)) j.val (by simpa using hj1)
  simp only [Bits.cast, fin_cast_symm_self, AigerSeq.evalLit, Fin.val_cast,
    aigEnv_zero_reg hI1' hL1 rfl _ _ (Bits.zero 0),
    aigEnv_zero_reg hI2' hL2 rfl _ _ (Bits.zero 0),
    AigGrind.aig_array_getD_eq_getElem hj1, AigGrind.aig_array_getD_eq_getElem hj2] at ho1' ho2'
  dsimp only [WordModule.evalComb, WordModule.step]
  rw [← ho1', ← ho2']
  simpa using hmbit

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
  have hte := aigPair_stepMiter_implies_traceEquiv hg1 hg2 hrm hp (hI2.trans hI1.symm)
    (hO2.trans hO1.symm) (verifyCecFraig_sound (buildStepMiterProb_wf hg1 hg2 hrm hp) hver)
  refine ⟨by rwa [hI1, hL1, hL2] at hrm,
    traceEquiv_eq_both (hcirc1 rm.piConsts) (hcirc2 rm.piConsts)
      (fun _ _ => regCorr_cast_both _ _) hte⟩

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
  obtain ⟨hg1, hI1, _, hO1, _, hcirc1⟩ := compileWordToAigSeq_sound m1 hwf1 hc1
  obtain ⟨hg2, hI2, _, hO2, _, hcirc2⟩ := compileWordToAigSeq_sound m2 hwf2 hc2
  exact traceEquiv_eq_both (hcirc1 rm.piConsts) (hcirc2 rm.piConsts) (fun _ _ _ => trivial)
    (aigPair_stepMiter_implies_traceEquiv_from_reset hg1 hg2 hrm hrst hp (hI2.trans hI1.symm)
      (hO2.trans hO1.symm) (verifyCecFraig_sound (buildStepMiterProb_wf hg1 hg2 hrm hp) hver))

/-! ## 4. Direct Structural Gate-Level Netlist Bridges (`lower_step_sound` &
  `lowerElabToAig_sound`) -/

private theorem wordComb_step_core {In Out : List Nat}
    (m : WordCombModule In Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {nl : ElabNetlist} {aig : Aig} {outLits : Array UInt32}
    (hIn : nl.piIds.size = In.sum) (hReg : nl.flops.size = 0) (hOut : nl.poSigs.size = Out.sum)
    (hOutOk : ∀ inp st (j : Fin nl.poSigs.size),
      aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0) = evalNetlistOut nl inp st j)
    (hchk : checkMergePairWf g.toAig g.outs.toList aig outLits.toList = true)
    (hm : MiterEquiv (mergeMiterProb g.toAig g.outs.toList aig outLits.toList).toMiter)
    (ins : BitVecs In) (st : Bits nl.flops.size) :
    unpackBits (Bits.cast hOut (evalNetlistOut nl (Bits.cast hIn.symm (packBits ins)) st)) =
      m.evalComb ins := by
  obtain ⟨hw0, hw1, hA, hbd, _, _, hlen, ho0, ho1⟩ := elim_checkMergePairWf hchk
  have heq := mergeMiter_equiv hw0 hw1 hA hbd hlen ho0 ho1 hm
  obtain ⟨hgWf, _, hLg, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  obtain ⟨hI', _, hO', hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  apply packBits_injective; rw [packBits_unpackBits]; funext j
  have hjGs : j.val < g.outs.size := by rw [hgWf.outs_sz, hOg]; exact j.isLt
  have hjNs : j.val < outLits.size := by
    have : g.outs.toList.length = outLits.toList.length := hlen
    simp at this; omega
  have ho_j := congrFun (hev ins ()).2 (j.cast hO'.symm)
  have hnlOut := hOutOk (Bits.cast hIn.symm (packBits ins)) st (j.cast hOut.symm)
  simp only [Fin.val_cast, encodeEnv_eq_aigEnv, aigEnv_zero_reg hIn hReg rfl _ _ (Bits.zero 0),
    AigGrind.aig_array_getD_eq_getElem hjNs] at hnlOut
  simp only [Bits.cast, fin_cast_symm_self, AigerSeq.evalLit, Fin.val_cast,
    aigEnv_zero_reg hI' hLg rfl _ _ (Bits.zero 0),
    AigGrind.aig_array_getD_eq_getElem hjGs] at ho_j ⊢
  dsimp only [WordModule.evalComb, WordModule.step]
  change evalNetlistOut nl (Bits.cast hIn.symm (packBits ins)) st (j.cast hOut.symm) = _
  rw [← hnlOut, ← ho_j]
  simpa only [← Array.getElem_toList] using
    (heq (AigerSeq.aigEnv (packBits ins) (Bits.zero 0)) j.val (by simpa using hjGs)).symm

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
        m.evalComb ins :=
  wordComb_step_core m hwf hc hIn hReg hOut (lowerElabToAig_sound hnlWf hlow).2.2 hchk hm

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
  exact wordComb_eq_elabNetlist_of_miterEquiv m hwf hc hnlWf hlow hIn hReg hOut hchk
    (verifyCecFraig_sound (mergeMiterProb_wf hw0 hw1 hA hbd hne hle hlen ho0 ho1) hver)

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
  have hsound := lower_step_sound vmod lib lc hlow
  exact wordComb_step_core m hwf hc hIn hReg hOut (fun i s j => congrFun (hsound.2.2 i s) j) hchk
    (verifyCecFraig_sound (mergeMiterProb_wf hw0 hw1 hA hbd hne hle hlen ho0 ho1) hver)

private theorem array_append_getElem_left {a b : Array UInt32} {j : Nat} (hj : j < a.size)
    (h : j < (a.toList ++ b.toList).length) : (a.toList ++ b.toList)[j]'h = a.getD j 0 := by
  rw [List.getElem_append_left (by simpa using hj), AigGrind.aig_array_getD_eq_getElem hj]; rfl

private theorem array_append_getElem_right {a b : Array UInt32} {n i : Nat}
    (hn : a.size = n) (hi : i < b.size) (h : n + i < (a.toList ++ b.toList).length) :
    (a.toList ++ b.toList)[n + i]'h = b.getD i 0 := by
  subst hn
  rw [List.getElem_append_right (by simp), AigGrind.aig_array_getD_eq_getElem hi]
  simp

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
        (m.toSeqCircuit []).outFn inp st := fun inp st => by
    have hρ : encodeEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st) =
        AigerSeq.aigEnv (Bits.cast hI'.symm inp) (Bits.cast hL'.symm st) := by
      rw [encodeEnv_eq_aigEnv, aigEnv_cast_eq hIn hReg, aigEnv_cast_eq hI' hL']
    have hEval := hev (unpackBits inp) (unpackBits st)
    rw [packBits_unpackBits, packBits_unpackBits] at hEval
    constructor
    · funext i
      have hi1 := congrFun hEval.1 (i.cast hL'.symm)
      simp only [Bits.cast, fin_cast_symm_self] at hi1
      have hidx : Out.sum + i.val < (g.outs.toList ++ g.latchNext.toList).length := by
        simp [hgWf.outs_sz, hOg, hgWf.latchNext_sz, hLg, i.isLt]
      have hmbit := heq (AigerSeq.aigEnv (Bits.cast hI'.symm inp) (Bits.cast hL'.symm st))
        (Out.sum + i.val) hidx
      rw [array_append_getElem_right (hgWf.outs_sz.trans hOg)
            (by rw [hgWf.latchNext_sz, hLg]; exact i.isLt),
          array_append_getElem_right (hOutSz.trans hOut) (by omega)] at hmbit
      simp only [circ, mkElabSeqCircuit, WordModule.toSeqCircuit, WordModule.step, Bits.cast]
      change aig.evalLit _ (nextLits.getD i.val 0) = _
      rw [hρ, ← hi1]; exact hmbit.symm
    · funext j
      have hj1 := congrFun hEval.2 (j.cast hO'.symm)
      simp only [Bits.cast, fin_cast_symm_self] at hj1
      have hidx : j.val < (g.outs.toList ++ g.latchNext.toList).length := by
        simp [hgWf.outs_sz, hOg]; omega
      have hmbit := heq (AigerSeq.aigEnv (Bits.cast hI'.symm inp) (Bits.cast hL'.symm st))
        j.val hidx
      rw [array_append_getElem_left (by rw [hgWf.outs_sz, hOg]; exact j.isLt),
          array_append_getElem_left (by omega)] at hmbit
      simp only [circ, mkElabSeqCircuit, WordModule.toSeqCircuit, WordModule.step, Bits.cast]
      change aig.evalLit _ (outLits.getD j.val 0) = _
      rw [hρ, ← hj1]; exact hmbit.symm
  have hStepMiter : StepMiterHolds (m.toSeqCircuit []) circ hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG) (fun _ _ => True) := by
    intro inp sG sI _ _ _ hR _
    have hsI := (Bits.cast_eq_iff hReg sI sG).mp hR
    subst hsI
    exact ⟨(hStepBits inp sG).2, (hStepBits inp sG).1, trivial⟩
  refine ⟨fun ins regs => ?_,
    fun sG0 sI0 hG hI hR0 tr hAG hAI t =>
      simStep_implies_traceEquiv hStepMiter sG0 sI0 hG hI ⟨hR0, trivial⟩ tr hAG hAI t,
    fun s0 tr k => ?_⟩
  · have hsb := hStepBits (packBits ins) (packBits regs)
    constructor <;> apply packBits_injective <;> rw [packBits_unpackBits]
    · have h1 : Bits.cast hReg (evalNetlistNext true nl (Bits.cast hIn.symm (packBits ins))
          (Bits.cast hReg.symm (packBits regs))) =
          Bits.cast hReg (circ.nextState (Bits.cast hIn.symm (packBits ins))
            (Bits.cast hReg.symm (packBits regs))) := funext fun _ => (hNextOk _ _ _).symm
      rw [h1, hsb.1]; simp [WordModule.toSeqCircuit, unpackBits_packBits]
    · have h2 : Bits.cast hOut (evalNetlistOut nl (Bits.cast hIn.symm (packBits ins))
          (Bits.cast hReg.symm (packBits regs))) =
          Bits.cast hOut (circ.outFn (Bits.cast hIn.symm (packBits ins))
            (Bits.cast hReg.symm (packBits regs))) := funext fun _ => (hOutOk _ _ _).symm
      rw [h2, hsb.2]; simp [WordModule.toSeqCircuit, unpackBits_packBits]
  · have hStInv : ∀ t,
        Bits.cast hReg (Cec.Seq.stateAt circ (Bits.cast hReg.symm (packBits s0))
          (fun j => Bits.cast hIn.symm (packBits (tr j))) t) = packBits (m.stepN s0 tr t) := by
      intro t; induction t with
      | zero => funext _; rfl
      | succ t ih =>
        have hsEq := (Bits.cast_eq_iff hReg _ _).mp ih
        change Bits.cast hReg (circ.nextState _ (Cec.Seq.stateAt circ _ _ t)) =
          packBits (m.step (tr t) (m.stepN s0 tr t)).1
        rw [hsEq]
        exact (hStepBits _ _).1.trans (by simp [WordModule.toSeqCircuit, unpackBits_packBits])
    refine ⟨by rw [hStInv k, unpackBits_packBits], ?_⟩
    have hsEq := (Bits.cast_eq_iff hReg _ _).mp (hStInv k)
    change unpackBits (Bits.cast hOut (circ.outFn _ (Cec.Seq.stateAt circ _ _ k))) =
      (m.step (tr k) (m.stepN s0 tr k)).2
    rw [hsEq]
    exact (congrArg unpackBits (hStepBits _ _).2).trans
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
  obtain ⟨p', hp', hmeq⟩ := hcec
  rw [hsb, parseCecProb_encodeCecProbOf (buildStepMiterProb_wf hg0 hg1 hrm hp),
    Option.some.injEq] at hp'
  subst hp'
  obtain ⟨hIeq, hOeq⟩ := buildStepMiterProb_io hp
  refine ⟨hIeq.symm.trans hI0, hOeq.symm.trans hO0, by rwa [hI0, hL0] at hrm,
    traceEquiv_eq_left (hcirc0 rm.piConsts) (fun _ _ => regCorr_cast_both _ rfl)
      (aigPair_stepMiter_implies_traceEquiv hg0 hg1 hrm hp hIeq.symm hOeq.symm hmeq)⟩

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
  obtain ⟨ga, g1, rm, _, hrm, hPa, hP1, hRm, _, hIeq, hOeq, hIn', hOut', hTe⟩ := hfd
  rw [parseAigerSeq_encodeAigerSeq hg0 (by omega), Option.some.injEq] at hPa
  subst hPa
  have hpiNil : rm.piConsts = [] := by
    unfold parseRMap at hRm; simp only [List.isEmpty_nil, ↓reduceIte] at hRm
    split at hRm
    · cases hRm; rfl
    · cases hRm
  refine ⟨g1, hP1, hIeq.symm.trans hI0, hOeq.symm.trans hO0, fun hL1 ins => ?_⟩
  have h0 := hTe (Bits.zero g0.L) (Bits.zero g1.L)
    (fun i => by have := i.isLt; simp only [hL0, List.sum_nil] at this; omega)
    (fun i => by have := i.isLt; omega)
    ⟨fun i => by have := i.isLt; omega, trivial⟩
    (fun _ => Bits.cast hI0.symm (packBits ins))
    (fun _ _ hc' => nomatch (hpiNil ▸ hc')) (fun _ _ hc' => nomatch (hpiNil ▸ hc')) 0
  simp only [Cec.Seq.runTrace_snd, Cec.Seq.stateAt_zero, AigerSeq.toSeqCircuit] at h0
  apply packBits_injective; rw [packBits_unpackBits]
  have hCast : Bits.cast (hOeq.symm.trans hO0)
      (evalCombBits g1 (Bits.cast (hIeq.symm.trans hI0).symm (packBits ins))) =
      Bits.cast hO0 (Bits.cast hOut' (evalCombBits g1
        (Bits.cast hIn'.symm (Bits.cast hI0.symm (packBits ins))))) := by
    funext _; simp [Bits.cast, evalCombBits]
  rw [hCast]; unfold evalCombBits; rw [h0]
  obtain ⟨_, hL', hO', hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  funext j
  have ho_j := congrFun (hev ins ()).2 (j.cast hO'.symm)
  simp only [Bits.cast, fin_cast_symm_self, Fin.val_cast] at ho_j ⊢
  rw [bits_eq_of_zero hL0 (Bits.zero g0.L) (Bits.cast hL'.symm (packBits ()))]
  exact ho_j

private theorem parseRMap_encodeRMapFull_eq {rm rm' : RMap} {I0 L0 L1 L1' : Nat}
    (hrmWf : rm.Wf I0 L0 L1) (hI0 : I0 ≤ 2 ^ 32) (hL0 : L0 ≤ 2147483646) (hL1 : L1 < 2 ^ 32)
    (hNP : rm.piConsts.length < 2 ^ 32)
    (hRm : parseRMap (encodeRMapFull rm) I0 L0 L1' = some rm') :
    L1' = L1 ∧ rm' = rm := by
  have hround := parseRMap_encodeRMapFull hrmWf hI0 hL0 hL1 hNP
  have hL1eq : L1' = L1 := by
    unfold parseRMap at hRm hround
    have hne : (encodeRMapFull rm).isEmpty = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hRm hround
    cases hrd : rd32List (encodeRMapFull rm) 4 0 #[] <;> simp only [hrd] at hRm hround
    · cases hRm
    · split at hRm
      · next hc1 =>
        split at hround
        · next hc2 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc1 hc2
          exact hc1.1.2.symm.trans hc2.1.2
        · cases hround
      · cases hRm
  subst hL1eq
  exact ⟨rfl, Option.some.inj (hRm.symm.trans hround)⟩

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
  obtain ⟨ga, g1, rm', _, hrm', hPa, hP1, hRm, _, hIeq, hOeq, _, _, hTe⟩ := hfd
  rw [parseAigerSeq_encodeAigerSeq hg0 (by omega), Option.some.injEq] at hPa
  subst hPa
  have hM := hg0.m_le; unfold AigerSeq.M at hM
  obtain ⟨hL1eq, hrmEq⟩ := parseRMap_encodeRMapFull_eq (by rwa [hI0, hL0])
    (by omega) (by omega) hL1 hNP hRm
  cases hrmEq
  exact ⟨g1, hP1, hL1eq, hIeq.symm.trans hI0, hOeq.symm.trans hO0,
    traceEquiv_eq_left (hcirc0 rm.piConsts) (fun _ _ => regCorr_cast_both _ rfl) hTe⟩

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
  obtain ⟨h0, h1, rm', _, hrm', hP0, hP1, _, hC1, hRm, hRst, _, hIeq, hOeq, _, _, hTe⟩ := hfd19
  rw [parseAiger19_encodeAigerSeq hg0 (by omega), Option.some.injEq] at hP0
  subst hP0
  dsimp only [Aiger19.ofSeq] at hRm hRst hIeq hOeq hrm' hTe
  have hM := hg0.m_le; unfold AigerSeq.M at hM
  obtain ⟨_, hrmEq⟩ := parseRMap_encodeRMapFull_eq (by rwa [hI0, hL0])
    (by omega) (by omega) hL1 hNP hRm
  cases hrmEq
  exact ⟨h1, hP1, hC1, hRst, hIeq.symm.trans hI0, hOeq.symm.trans hO0,
    traceEquiv_eq_left (hcirc0 rm.piConsts) (fun _ _ _ => trivial)
      (traceEquiv_from_reset hrm' hRst hTe)⟩

/-! ## 6. `Arisca` (`SPEC_MITER` & Unsigned Multiplier) Bridges -/

private theorem boolListToNat_bits (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    (BitVec.ofNat xs.length (boolListToNat xs)).getLsbD i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    cases i with
    | zero => cases b <;> simp [boolListToNat]
    | succ k =>
      have hk : k < rest.length := by simpa using hi
      have hdiv : (b.toNat + 2 * boolListToNat rest) / 2 = boolListToNat rest := by
        cases b <;> simp <;> omega
      simpa only [boolListToNat, Nat.testBit_succ, List.getElem_cons_succ, hdiv,
        BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and] using ih k hk

private theorem boolList_eq_of_bv_eq {w : Nat} {xs ys : List Bool}
    (hx : xs.length = w) (hy : ys.length = w)
    (hbv : BitVec.ofNat w (boolListToNat xs) = BitVec.ofNat w (boolListToNat ys)) :
    xs = ys :=
  List.ext_getElem (hx.trans hy.symm) fun i hi1 hi2 => by
    have h1 := boolListToNat_bits xs i hi1; have h2 := boolListToNat_bits ys i hi2
    rw [hx] at h1; rw [hy] at h2; rw [← h1, ← h2, hbv]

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
    simp only [Option.some.injEq] at hm; subst hm
    have hg0A : g0.toAig.A = g0.I := by simp [AigerSeq.toAig, hL0]
    have hg0N : g0.toAig.nodes.size = g0.A := hwf0.ands_sz
    have hg1A : g1.toAig.A = g1.I := by simp [AigerSeq.toAig, hL1]
    have hg1N : g1.toAig.nodes.size = g1.A := hwf1.ands_sz
    have hMax' : 2 * (g0.toAig.A + g0.toAig.nodes.size + g1.toAig.nodes.size) + 1 < 2 ^ 32 := by
      unfold aigerMaxM at hMax; omega
    let mkGate : UInt32 × UInt32 → UInt32 × UInt32 := fun (r1, r0) =>
      let s1 := shiftLit g0.I g0.A r1
      let s0 := shiftLit g0.I g0.A r0
      if s1 > s0 then (s0, s1) else (s1, s0)
    have hgate : ∀ p,
        let s1 := shiftLit g0.toAig.A g0.toAig.nodes.size p.1
        let s2 := shiftLit g0.toAig.A g0.toAig.nodes.size p.2
        mkGate p = (s1, s2) ∨ mkGate p = (s2, s1) := fun (r1, r0) => by
      dsimp only [mkGate]; rw [hg0A, hg0N]; split
      · exact .inr rfl
      · exact .inl rfl
    obtain ⟨hext0, hwfAigM, hevR⟩ := shiftedMerge_props mkGate hgate
      (AigerSeq.toAig_wf hwf0) (AigerSeq.toAig_wf hwf1) (by omega) hMax'
    let gM' : AigerSeq := {
      I := g0.I, L := 0, O := g0.O + g1.O, A := g0.A + g1.A,
      latchNext := #[], latchReset := #[],
      outs := g0.outs ++ g1.outs.map (shiftLit g0.I g0.A),
      ands := g0.ands ++ g1.ands.map mkGate }
    have htoAigEq : gM'.toAig =
        { A := g0.toAig.A, nodes := g0.toAig.nodes ++ g1.toAig.nodes.map mkGate } := by
      simp [AigerSeq.toAig, gM', hL0]
    rw [← htoAigEq] at hext0 hwfAigM hevR
    have hwfM : gM'.Wf := by
      refine ⟨by dsimp only [AigerSeq.M, gM']; unfold aigerMaxM at hMax; omega, rfl, rfl,
        by simp [gM', hwf0.outs_sz, hwf1.outs_sz], by simp [gM', hwf0.ands_sz, hwf1.ands_sz],
        (fun _ hi => by simp [gM'] at hi), fun j hj => ?_, fun j hj => ?_⟩
      · simp only [gM', Array.size_append, Array.size_map, hwf0.outs_sz, hwf1.outs_sz] at hj
        by_cases hj0 : j < g0.O
        · have hj0' : j < g0.outs.size := by rw [hwf0.outs_sz]; exact hj0
          have h := hwf0.outs_bd j hj0'
          simp only [gM', Array.getElem_append_left hj0', AigerSeq.M] at h ⊢; omega
        · have hge : g0.outs.size ≤ j := by rw [hwf0.outs_sz]; omega
          have hj1 : j - g0.outs.size < g1.outs.size := by rw [hwf0.outs_sz, hwf1.outs_sz]; omega
          have h := hwf1.outs_bd (j - g0.outs.size) hj1
          have hlsr : (g1.outs[j - g0.outs.size] >>> 1).toNat ≤ g1.M := by
            rw [AigGrind.u32_lsr1_toNat]; omega
          have hnode := shiftLit_node g0.I g0.A g1.outs[j - g0.outs.size]
            (by unfold AigerSeq.M at hlsr; omega)
          rw [AigGrind.u32_lsr1_toNat] at hnode
          simp only [gM', Array.getElem_append_right hge, Array.getElem_map, AigerSeq.M]
          unfold AigerSeq.M at hlsr; split at hnode <;> omega
      · have hwfJ := hwfAigM j hj
        simp only [AigerSeq.toAig, gM', Nat.add_zero] at hwfJ ⊢
        refine ⟨hwfJ.1, hwfJ.2, ?_⟩
        by_cases hj0 : j < g0.ands.size
        · simpa only [Array.getElem_append_left hj0] using (hwf0.ands_wf j hj0).2.2
        · simp only [Array.getElem_append_right (Nat.le_of_not_lt hj0), Array.getElem_map, mkGate]
          split
          · exact Nat.le_of_lt ‹_›
          · next hnot => exact Nat.le_of_not_lt hnot
    refine ⟨hwfM, rfl, rfl, hI, hL0, hL1, hO, by dsimp [gM']; omega, fun iv => ?_⟩
    change gM'.evalComb iv = g0.evalComb iv ++ g1.evalComb iv
    apply List.ext_getElem (by simp [AigerSeq.evalComb, gM'])
    intro j hj1 _
    let ρM := AigerSeq.aigEnv (fun i : Fin g0.I => iv i.val) (Bits.zero 0)
    have hρ0 : AigerSeq.aigEnv (fun i : Fin g0.I => iv i.val) (Bits.zero g0.L) = ρM :=
      aigEnv_zero_reg (I1 := g0.I) rfl hL0 rfl (fun i => iv i.val) _ _
    have hρ1 : AigerSeq.aigEnv (fun i : Fin g1.I => iv i.val) (Bits.zero g1.L) = ρM :=
      aigEnv_zero_reg (I1 := g1.I) hI.symm hL1 rfl (fun i => iv i.val) _ _
    by_cases hj0 : j < g0.O
    · have hj0s : j < g0.outs.size := by rw [hwf0.outs_sz]; exact hj0
      have hjM : j < gM'.outs.size := by simp [gM', hwf0.outs_sz, hwf1.outs_sz]; omega
      rw [List.getElem_append_left (by simp [AigerSeq.evalComb, hj0])]
      simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit, hρ0, ρM,
        AigGrind.aig_array_getD_eq_getElem hjM, AigGrind.aig_array_getD_eq_getElem hj0s]
      simp only [gM', Array.getElem_append_left hj0s]
      have hbd0 := hwf0.outs_bd j hj0s
      exact Aig.evalLit_extend_node hext0
        (by rw [AigGrind.u32_lsr1_toNat, hg0A, hg0N]; unfold AigerSeq.M at hbd0; omega)
    · have hj1s : j - g0.O < g1.outs.size := by
        simp only [AigerSeq.evalComb, gM', List.length_ofFn] at hj1; rw [hwf1.outs_sz]; omega
      have hjM : j < gM'.outs.size := by simp [gM', hwf0.outs_sz]; omega
      have hgeS : g0.outs.size ≤ j := by rw [hwf0.outs_sz]; omega
      rw [List.getElem_append_right (by simp [AigerSeq.evalComb]; omega)]
      simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit, List.length_ofFn, hρ1, ρM,
        AigGrind.aig_array_getD_eq_getElem hjM, AigGrind.aig_array_getD_eq_getElem hj1s]
      simp only [gM', Array.getElem_append_right hgeS, Array.getElem_map, hwf0.outs_sz]
      have hbd1 := hwf1.outs_bd (j - g0.O) hj1s
      rw [hg0A, hg0N] at hevR
      exact hevR _ (by rw [AigGrind.u32_lsr1_toNat, hg1A, hg1N]; unfold AigerSeq.M at hbd1; omega)
  · cases hm

private theorem iv_of_bits_cast {I W : Nat} (hI : W = I) (b : Bits W) :
    (fun k => if hk : k < I then Bits.cast hI b ⟨k, hk⟩ else false) =
    (fun k => if hk : k < W then b ⟨k, hk⟩ else false) := by
  subst hI; rfl

private theorem evalComb_cast_getD {g : AigerSeq} {W : Nat} (hI : W = g.I) (b : Bits W)
    (j : Fin g.O) :
    (g.evalComb fun k => if hk : k < W then b ⟨k, hk⟩ else false).getD j.val false =
      evalCombBits g (Bits.cast hI b) j := by
  rw [← iv_of_bits_cast hI b, evalComb_getD_eq_evalCombBits]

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
  obtain ⟨hwfM, hLM, _, hI01, _, _, hO01, hOM, hCombM⟩ := buildAriscaMiterAiger_spec hg0 hg1 hm
  have hO0w : g0.O = w := by simpa using hO0
  have hO1w : g1.O = w := hO01.symm.trans hO0w
  have hI1 : g1.I = In.sum := hI01.symm.trans hI0
  obtain ⟨ga, hPa, hProp⟩ := har
  rw [arisca_parseAig_encodeAigerSeq hwfM hLM (by omega), Option.some.injEq] at hPa
  subst hPa
  simp only [ariscaCircuitProp, ↓reduceIte] at hProp
  have hHalf : gM.toArisca.outs.length / 2 = w := by
    simp [AigerSeq.toArisca, hwfM.outs_sz, hOM, hO0w]; omega
  obtain ⟨hI', hL', _, hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  refine ⟨hI1, hO1w, fun ins => ?_⟩
  let iv : Nat → Bool := fun k => if hk : k < In.sum then packBits ins ⟨k, hk⟩ else false
  have hSliceEq := hProp.2.2.2 iv
  rw [hHalf, toArisca_outSlice gM hwfM hLM iv 0 w, toArisca_outSlice gM hwfM hLM iv w w,
    hCombM iv] at hSliceEq
  have hLen0 : (g0.evalComb iv).length = w := by simp [AigerSeq.evalComb, hO0w]
  have hLen1 : (g1.evalComb iv).length = w := by simp [AigerSeq.evalComb, hO1w]
  rw [List.drop_zero, ← hLen0, List.take_left, List.drop_left, hLen0, ← hLen1, List.take_length,
    hLen1] at hSliceEq
  have hListEq := boolList_eq_of_bv_eq hLen0 hLen1 hSliceEq
  apply packBits_injective; rw [packBits_unpackBits]; funext j
  have hjw : j.val < w := by simpa using j.isLt
  have hbitEq := congrArg (fun xs : List Bool => xs.getD j.val false) hListEq
  have h1 := evalComb_cast_getD (g := g1) hI1.symm (packBits ins) ⟨j.val, by omega⟩
  have h0 := evalComb_cast_getD (g := g0) hI'.symm (packBits ins) ⟨j.val, by omega⟩
  have ho_j := congrFun (hev ins ()).2 ⟨j.val, by omega⟩
  simp only [Bits.cast] at ho_j ⊢
  change evalCombBits g1 (Bits.cast hI1.symm (packBits ins)) (j.cast hO1w.symm) = _
  rw [show j.cast hO1w.symm = ⟨j.val, by omega⟩ from rfl, ← h1, ← hbitEq, h0]
  unfold evalCombBits
  rw [bits_eq_of_zero hL0 (Bits.zero g0.L) (Bits.cast hL'.symm (packBits ())), ho_j]
  congr 1

private theorem inWordL_false_range' (n : Nat) (iv : Nat → Bool) (off : Nat) :
    ∀ (k s : Nat),
      Arisca.inWordL false n iv off (List.range' s k) =
        ((2 ^ s : Nat) : Int) * ((bitsToNat k fun i : Fin k => iv (off + s + i.val) : Nat) : Int)
  | 0, _ => by simp [List.range', Arisca.inWordL, bitsToNat]
  | k + 1, s => by
    rw [List.range'_succ, Arisca.inWordL, inWordL_false_range' n iv off k (s + 1)]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, bitsToNat, Nat.add_zero, Nat.pow_succ,
      show (fun i : Fin k => iv (off + (s + 1) + i.val)) =
        (fun i : Fin k => iv (off + s + (i.val + 1))) by funext; congr 1; omega]
    rcases Bool.eq_false_or_eq_true (iv (off + s)) with hb | hb <;> simp only [hb]
    · simp only [Bool.toNat_true, ↓reduceIte]; push_cast
      rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
    · simp only [Bool.toNat_false, Bool.false_eq_true, ↓reduceIte]; push_cast; simp [Int.mul_assoc]

private theorem inWord_false_bv {w : Nat} (iv : Nat → Bool) (off : Nat) (v : BitVec w)
    (h : ∀ j < w, iv (off + j) = v.getLsbD j) :
    Arisca.inWord false w iv off = (v.toNat : Int) := by
  unfold Arisca.inWord
  rw [List.range_eq_range', inWordL_false_range' w iv off w 0,
    show (fun i : Fin w => iv (off + 0 + i.val)) = (fun i : Fin w => v.getLsbD i.val) from
      funext fun i => by rw [Nat.add_zero]; exact h i.val i.isLt,
    bitsToNat_getLsbD]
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
  simp only [ariscaCircuitProp, show (0#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte] at har
  intro a b
  let iv : Nat → Bool := fun k =>
    if hk : k < w + w then packBits (ws := [w, w]) (a, b, ()) ⟨k, by simp [hk]⟩ else false
  have hWord := har.2 iv
  rw [toArisca_outWord g hwf hL iv, show g.toArisca.outs.length = outW by
      simp [AigerSeq.toArisca, hwf.outs_sz, hO],
    show g.toArisca.I / 2 = w by simp [AigerSeq.toArisca, hI]; omega,
    show decide ((0#32 : BitVec 32) = 1#32) = false by decide,
    inWord_false_bv iv 0 a (fun j hj => by
      dsimp [iv]; simp [show j < w + w by omega, packBits, hj]),
    inWord_false_bv iv w b (fun j hj => by
      dsimp [iv]; simp [show w + j < w + w by omega, packBits, show ¬(w + j < w) by omega, hj])]
    at hWord
  have hofInt : ∀ x : BitVec w, BitVec.ofInt outW (x.toNat : Int) = x.setWidth outW := fun x =>
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, ← Int.natCast_emod, Int.toNat_natCast])
  rw [hofInt a, hofInt b] at hWord
  apply packBits_injective; rw [packBits_unpackBits]; funext j
  have hjo : j.val < outW := by simpa using j.isLt
  have h1 := evalComb_getD_eq_evalCombBits g
    (Bits.cast (by simp [hI]) (packBits (ws := [w, w]) (a, b, ()))) ⟨j.val, by omega⟩
  have hivEq : (fun k => if hk : k < g.I then
      Bits.cast (by simp [hI]) (packBits (ws := [w, w]) (a, b, ())) ⟨k, hk⟩ else false) = iv := by
    rw [iv_of_bits_cast (by simp [hI])]; funext k; dsimp only [iv]
    by_cases hk : k < w + w <;> simp [hk]
  rw [hivEq] at h1
  have hlenC : (g.evalComb iv).length = outW := by simp [AigerSeq.evalComb, hO]
  have hbit := boolListToNat_bits (g.evalComb iv) j.val (by omega)
  have hbitEq :
      (BitVec.ofNat (g.evalComb iv).length (boolListToNat (g.evalComb iv))).getLsbD j.val =
      (a.setWidth outW * b.setWidth outW).getLsbD j.val := by
    rw [← hWord, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, hlenC]
  change evalCombBits g _ ⟨j.val, by omega⟩ = _
  rw [← h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    ← hbit, hbitEq]
  simp only [packBits, hjo, ↓reduceDIte]

end

end LeanQbe.T.Examples.Quartz.Backend
