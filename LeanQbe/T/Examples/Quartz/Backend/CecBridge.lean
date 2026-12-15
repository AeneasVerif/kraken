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
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist

/-! ## 1. Miter Builders, Fast Helpers & Structural Netlist Wrappers -/

/-- Shift internal gate literals (`node > nPi`) by `+ shift`, keeping `0` and atoms `1..nPi`. -/
@[expose] public def shiftLit (nPi shift : Nat) (l : UInt32) : UInt32 :=
  if (l >>> 1).toNat ≤ nPi then l
  else UInt32.ofNat (2 * ((l >>> 1).toNat + shift) + (l &&& 1).toNat)

/-- Merge two AIGs sharing `g0.A` atoms (`g0` gates followed by shifted `g1` gates). -/
@[expose] public def mergeMiterAig (g0 g1 : Aig) : Aig where
  A := g0.A
  nodes := g0.nodes ++ g1.nodes.map fun gate =>
    (shiftLit g0.A g0.nodes.size gate.1, shiftLit g0.A g0.nodes.size gate.2)

/-- Build a `CecProb` pairing `outs0` of `g0` against `outs1` of `g1`. -/
@[expose] public def mergeMiterProb (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : CecProb where
  orig := mergeMiterAig g0 g1
  outs := outs0.zip (outs1.map (shiftLit g0.A g0.nodes.size))

/-- List-based `O(N)` kernel-fast mirror of `mergeMiterProb` (avoids `Array.append`/`Array.map`). -/
@[expose] public def fastMergeMiterProb (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : CecProb where
  orig := {
    A := g0.A
    nodes := (g0.nodes.toList ++ g1.nodes.toList.map fun gate =>
      (shiftLit g0.A g0.nodes.size gate.1, shiftLit g0.A g0.nodes.size gate.2)).toArray
  }
  outs := outs0.zip (outs1.map (shiftLit g0.A g0.nodes.size))

/-- List-based `O(N)` kernel-fast mirror of `buildStepMiterProb`. -/
@[expose] public def fastBuildStepMiterProb (g0 g1 : AigerSeq) (rm : RMap) : Option CecProb :=
  if buildStepMiterOk g0 g1 rm then
    let nPiM := g0.I + g0.L + rm.nFree
    let gates0 := g0.ands.toList.map fun g =>
      (remapGoldLit g0.I g0.L nPiM rm.piConsts g.1,
       remapGoldLit g0.I g0.L nPiM rm.piConsts g.2)
    let gates1 := g1.ands.toList.map fun g =>
      (remapImplLit g0.I g0.L g0.A nPiM rm g.1,
       remapImplLit g0.I g0.L g0.A nPiM rm g.2)
    some { orig := { A := nPiM, nodes := (gates0 ++ gates1).toArray }
         , outs := buildStepMiterOuts g0 g1 rm }
  else
    none

/-- Structurally recursive topological well-formedness check on gate lists. -/
@[expose] public def checkAigWfList (nPi idx : Nat) : List (UInt32 × UInt32) → Bool
  | [] => true
  | gate :: rest =>
    let lim := nPi + 1 + idx
    decide ((gate.1 >>> 1).toNat < lim) && decide ((gate.2 >>> 1).toNat < lim) &&
      checkAigWfList nPi (idx + 1) rest

/-- Decidable well-formedness check for an `Aig`. -/
@[expose] public def checkAigWf (g : Aig) : Bool :=
  checkAigWfList g.A 0 g.nodes.toList

/-- Decidable well-formedness & bounds check for `mergeMiterProb g0 outs0 g1 outs1`. -/
@[expose] public def checkMergePairWf (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : Bool :=
  checkAigWf g0 && checkAigWf g1 &&
  (g0.A == g1.A) &&
  decide (g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes) &&
  decide (1 ≤ outs0.length) && decide (outs0.length ≤ cecMaxOut) &&
  (outs0.length == outs1.length) &&
  outs0.all (fun l => decide ((l >>> 1).toNat < g0.A + 1 + g0.nodes.size)) &&
  outs1.all (fun l => decide ((l >>> 1).toNat < g1.A + 1 + g1.nodes.size))

/-- Bit-vector combinational evaluation of an `AigerSeq` (`L = 0` or zero-initialized latches). -/
@[expose] public def evalCombBits (g : AigerSeq) (inp : Bits g.I) : Bits g.O :=
  fun j => g.evalLit inp (Bits.zero g.L) (g.outs.getD j.val 0)

/-- `SeqCircuit` induced by an elaborated structural netlist `nl` and `(aig, nextLits, outLits)`. -/
@[expose] public def mkElabSeqCircuit (nl : ElabNetlist) (aig : Aig)
    (nextLits outLits : Array UInt32) : SeqCircuit where
  nIn := nl.piIds.size
  nOut := nl.poSigs.size
  nReg := nl.flops.size
  nextState := fun inp st i => aig.evalLit (encodeEnv nl inp st) (nextLits.getD i.val 0)
  outFn := fun inp st j => aig.evalLit (encodeEnv nl inp st) (outLits.getD j.val 0)
  blackboxes := nl.blackboxes

/-- Build a `2 * g0.O`-output combinational `AigerSeq` miter suitable for `Arisca` `SPEC_MITER`
(`spec = 2#32`), preserving canonical sorted gate operands (`r1 ≤ r0`). -/
@[expose] public def buildAriscaMiterAiger (g0 g1 : AigerSeq) : Option AigerSeq :=
  if g0.I == g1.I && g0.L == 0 && g1.L == 0 && g0.O == g1.O &&
      decide (g0.I + g0.A + g1.A ≤ aigerMaxM) then
    let shifted1 := g1.ands.map fun g =>
      let s1 := shiftLit g0.I g0.A g.1; let s0 := shiftLit g0.I g0.A g.2
      if s1 > s0 then (s0, s1) else (s1, s0)
    some {
      I := g0.I, L := 0, O := g0.O + g1.O, A := g0.A + g1.A,
      latchNext := #[], latchReset := #[],
      outs := g0.outs ++ g1.outs.map (shiftLit g0.I g0.A),
      ands := g0.ands ++ shifted1 }
  else none

/-- Extract value from `Option α` witnessed by `o.isSome = true`. -/
@[expose] public def optGet {α : Type} (o : Option α) (h : o.isSome = true) : α :=
  Option.casesOn (motive := fun o => o.isSome = true → α) o
    (fun h => absurd h Bool.false_ne_true) (fun a _ => a) h

/-- Force WHNF evaluation of `n : Nat` before passing to `k` during kernel reduction. -/
@[expose] public def forceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  Nat.casesOn (Nat.add n 0) (k 0) fun m => k (Nat.succ m)

/-- Direct list recursion shifting gate literal pairs `(g1, g2)` by `(a0, n0)`. -/
@[expose] public def fastShiftGates (a0 n0 : Nat) :
    List (UInt32 × UInt32) → List (UInt32 × UInt32)
  | [] => []
  | g :: gs => (shiftLit a0 n0 g.1, shiftLit a0 n0 g.2) :: fastShiftGates a0 n0 gs

/-- Direct list recursion checking `(l >>> 1).toNat < lim` over output literals. -/
@[expose] public def fastCheckOutsBound (lim : Nat) : List UInt32 → Bool
  | [] => true
  | l :: ls => decide ((l >>> 1).toNat < lim) && fastCheckOutsBound lim ls

/-- Kernel-fast `forceNat`-strict mirror of `checkMergePairWf`. -/
@[expose] public def fastCheckMergePairWf (g0 : Aig) (outs0 : List UInt32)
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
@[expose] public def fastMergeMiter (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : CecProb :=
  forceNat g0.A fun a0 =>
  let l0 := g0.nodes.toList
  let l1 := g1.nodes.toList
  forceNat l0.length fun n0 =>
    { orig := { A := a0, nodes := ⟨l0 ++ fastShiftGates a0 n0 l1⟩ }
    , outs := outs0.zip (outs1.map (shiftLit a0 n0)) }

/-- Kernel-fast combinational FRAIG CEC runner over compiled gold `Option AigerSeq` and
lowered netlist `Except String (Aig × Array UInt32 × Array UInt32)`. -/
@[expose] public def runCombCec (optGold : Option AigerSeq)
    (resLow : Except String (Aig × Array UInt32 × Array UInt32))
    (lim : Nat) (steps : List FraigStep) : Bool :=
  Option.casesOn optGold false fun gold =>
    Except.casesOn resLow (fun _ => false) fun p =>
      fastCheckMergePairWf gold.toAig gold.outs.toList p.1 p.2.2.toList &&
      verifyCecFraig lim (fastMergeMiter gold.toAig gold.outs.toList p.1 p.2.2.toList) steps

/-- Kernel-fast single-step sequential FRAIG CEC runner over compiled gold `Option AigerSeq` and
lowered netlist `Except String (Aig × Array UInt32 × Array UInt32)`. -/
@[expose] public def runSeqCec (optGold : Option AigerSeq)
    (resLow : Except String (Aig × Array UInt32 × Array UInt32))
    (poSz flSz lim : Nat) (steps : List FraigStep) : Bool :=
  Option.casesOn optGold false fun gold =>
    Except.casesOn resLow (fun _ => false) fun p =>
      let o0 := gold.outs.toList ++ gold.latchNext.toList
      let o1 := p.2.2.toList ++ p.2.1.toList
      ((p.2.2.size == poSz) && (p.2.1.size == flSz)) &&
      fastCheckMergePairWf gold.toAig o0 p.1 o1 &&
      verifyCecFraig lim (fastMergeMiter gold.toAig o0 p.1 o1) steps

/-- Kernel-fast inductive-invariant FRAIG CEC runner over compiled `Option Aiger19`,
decidable latch-bound checker `chkWf`, and miter builder `mkProb`. -/
@[expose] public def runIndInvCec {α : Type} (optG19 : Option Aiger19)
    (chkWf : Nat → α → Bool) (mkProb : Aiger19 → α → Option CecProb) (inv : α)
    (lim : Nat) (steps : List FraigStep) : Bool :=
  Option.casesOn optG19 false fun g19 =>
    chkWf g19.base.L inv &&
    Option.casesOn (mkProb g19 inv) false fun p => verifyCecFraig lim p steps

/-- Ascending contiguous `Nat` list `[cur, cur + 1, ..., cur + k - 1]`. -/
@[expose] public def gRangeGo (cur : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => cur :: gRangeGo (cur + 1) k

-- Compact `FraigStep` witness builders (`open FraigDSL`).
namespace FraigDSL

@[expose] public def z (n : Nat) : List Nat := List.replicate n 0
@[expose] public def r (lo hi : Nat) : List Nat :=
  if lo ≤ hi then gRangeGo lo (hi - lo + 1) else []
@[expose] public def fsS (c : Nat) (hs : List Nat) : FraigStep := .strash c hs
@[expose] public def fsE (t ref : Nat) (cs : List Nat) : FraigStep :=
  .equivSat t (UInt32.ofNat ref) cs
@[expose] public def fsO (cs : List Nat) : FraigStep := .outputSat cs

end FraigDSL

/-! ## 2. Miter Soundness & `Cec.Netlist` Atom-Env Agreement -/

public theorem fastMergeMiterProb_eq (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) :
    fastMergeMiterProb g0 outs0 g1 outs1 = mergeMiterProb g0 outs0 g1 outs1 := by
  unfold fastMergeMiterProb mergeMiterProb mergeMiterAig; congr 1; congr 1
  apply Array.toList_inj.mp
  rw [List.toList_toArray, Array.toList_append, Array.toList_map]

public theorem fastBuildStepMiterProb_eq (g0 g1 : AigerSeq) (rm : RMap) :
    fastBuildStepMiterProb g0 g1 rm = buildStepMiterProb g0 g1 rm := by
  unfold fastBuildStepMiterProb buildStepMiterProb
  cases buildStepMiterOk g0 g1 rm with
  | false => rfl
  | true =>
    dsimp only; congr 1; congr 1; congr 1; congr 1
    apply Array.toList_inj.mp
    rw [List.toList_toArray, Array.toList_append, Array.toList_map, Array.toList_map]

public theorem optGet_eq {α : Type} (o : Option α) (h : o.isSome = true) :
    o = some (optGet o h) := by
  cases o with
  | none => cases h
  | some _ => rfl

public theorem forceNat_eq {β : Type} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  cases n <;> rfl

public theorem fastShiftGates_eq (a0 n0 : Nat) (gs : List (UInt32 × UInt32)) :
    fastShiftGates a0 n0 gs =
      gs.map fun gate => (shiftLit a0 n0 gate.1, shiftLit a0 n0 gate.2) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => dsimp only [fastShiftGates]; rw [List.map_cons, ih]

public theorem fastCheckOutsBound_eq (lim : Nat) (os : List UInt32) :
    fastCheckOutsBound lim os = os.all (fun l => decide ((l >>> 1).toNat < lim)) := by
  induction os with
  | nil => rfl
  | cons l ls ih => dsimp only [fastCheckOutsBound]; rw [List.all_cons, ih]

public theorem fastCheckMergePairWf_eq (g0 : Aig) (o0 : List UInt32)
    (g1 : Aig) (o1 : List UInt32) :
    fastCheckMergePairWf g0 o0 g1 o1 = checkMergePairWf g0 o0 g1 o1 := by
  unfold fastCheckMergePairWf
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq,
    fastCheckOutsBound_eq, fastCheckOutsBound_eq]
  rfl

public theorem fastMergeMiter_eq {a0 : Aig} {o0 : List UInt32} {a1 : Aig} {o1 : List UInt32}
    {lim : Nat} {steps : List FraigStep}
    (h : verifyCecFraig lim (fastMergeMiter a0 o0 a1 o1) steps = true) :
    verifyCecFraig lim (mergeMiterProb a0 o0 a1 o1) steps = true := by
  suffices fastMergeMiter a0 o0 a1 o1 = mergeMiterProb a0 o0 a1 o1 by rwa [← this]
  rw [← fastMergeMiterProb_eq]; unfold fastMergeMiter
  rw [forceNat_eq, forceNat_eq, fastShiftGates_eq]; rfl

public theorem runCombCec_sound {optGold : Option AigerSeq}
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
  | none => cases h
  | some gold =>
    cases resLow with
    | error _ => cases h
    | ok p =>
      rcases p with ⟨aig, nx, outs⟩
      rcases Bool.and_eq_true _ _ |>.mp h with ⟨hchk, hver⟩
      exact ⟨gold, aig, nx, outs, rfl, rfl, fastCheckMergePairWf_eq _ _ _ _ ▸ hchk,
        fastMergeMiter_eq hver⟩

public theorem runSeqCec_sound {optGold : Option AigerSeq}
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
  | none => cases h
  | some gold =>
    cases resLow with
    | error _ => cases h
    | ok p =>
      rcases p with ⟨aig, nx, outs⟩
      rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, hver⟩
      rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hsz, hchk⟩
      rcases Bool.and_eq_true _ _ |>.mp hsz with ⟨hOutSz, hNxSz⟩
      exact ⟨gold, aig, nx, outs, rfl, rfl, beq_iff_eq.mp hOutSz, beq_iff_eq.mp hNxSz,
        fastCheckMergePairWf_eq _ _ _ _ ▸ hchk, fastMergeMiter_eq hver⟩

public theorem runIndInvCec_sound {α : Type} {optG19 : Option Aiger19}
    {chkWf : Nat → α → Bool} {mkProb : Aiger19 → α → Option CecProb} {inv : α}
    {lim : Nat} {steps : List FraigStep}
    (h : runIndInvCec optG19 chkWf mkProb inv lim steps = true) :
    ∃ (g19 : Aiger19) (p : CecProb),
      optG19 = some g19 ∧ chkWf g19.base.L inv = true ∧
      mkProb g19 inv = some p ∧ verifyCecFraig lim p steps = true := by
  unfold runIndInvCec at h
  cases optG19 with
  | none => cases h
  | some g19 =>
    dsimp only at h
    cases hp : mkProb g19 inv with
    | none =>
      rw [hp] at h; dsimp only at h; rw [Bool.and_false] at h; cases h
    | some p =>
      rw [hp] at h; dsimp only at h
      rcases Bool.and_eq_true _ _ |>.mp h with ⟨hc, hv⟩
      exact ⟨g19, p, rfl, hc, hp, hv⟩

private theorem checkAigWfList_sound (nPi : Nat) (idx : Nat) (gs : List (UInt32 × UInt32))
    (h : checkAigWfList nPi idx gs = true) :
    ∀ k (hk : k < gs.length),
      (gs[k].1 >>> 1).toNat < nPi + 1 + (idx + k) ∧
      (gs[k].2 >>> 1).toNat < nPi + 1 + (idx + k) := by
  induction gs generalizing idx with
  | nil => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | cons g rest ih =>
    dsimp only [checkAigWfList] at h
    rcases Bool.and_eq_true _ _ |>.mp h with ⟨hg, hrest⟩
    rcases Bool.and_eq_true _ _ |>.mp hg with ⟨h1, h2⟩
    intro k hk
    cases k with
    | zero =>
      rw [Nat.add_zero]; exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
    | succ k =>
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      have hrec := ih (idx + 1) hrest k hk'
      rw [Nat.add_assoc idx 1 k, Nat.add_comm 1 k] at hrec
      exact hrec

public theorem aigWf_of_checkAigWf {g : Aig} (h : checkAigWf g = true) : g.Wf := fun i hi => by
  have h1 := checkAigWfList_sound g.A 0 g.nodes.toList h i (Array.length_toList.symm ▸ hi)
  rw [Nat.zero_add, Array.getElem_toList] at h1
  exact h1

private theorem list_getD_eq_getElem {α : Type} {xs : List α} {i : Nat} {d : α}
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem two_aigerMaxM_lt_u32 : 2 * aigerMaxM + 1 < 2 ^ 32 := by decide
private theorem two_cecMaxNodes_lt_u32 : 2 * cecMaxNodes + 1 < 2 ^ 32 := by decide
private theorem aigerMaxM_le_u32 : aigerMaxM ≤ 2 ^ 32 := by decide
private theorem aigerMaxM_le_rmapMax : aigerMaxM ≤ 2147483646 := by decide

private theorem u32_fit_of_le_aigerMaxM {n : Nat} (h : n ≤ aigerMaxM) : 2 * n + 1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h)) two_aigerMaxM_lt_u32

private theorem u32_fit_merge {a n0 n1 : Nat} (h : a + 1 + n0 + n1 < cecMaxNodes) :
    2 * (a + n0 + n1) + 1 < 2 ^ 32 :=
  have hlt : a + n0 + n1 < cecMaxNodes := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right a 1) n0) n1) h
  Nat.lt_trans (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hlt Nat.zero_lt_two))
    two_cecMaxNodes_lt_u32

private theorem shiftLit_fit_bound {n shift bound : Nat} (hn : n ≤ bound)
    (hfit : 2 * (bound + shift) + 1 < 2 ^ 32) : 2 * (n + shift) + 1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hn shift)) 1) hfit

private theorem shiftLit_parts (nPi shift : Nat) (l : UInt32)
    (hfit : 2 * ((l >>> 1).toNat + shift) + 1 < 2 ^ 32) :
    ((shiftLit nPi shift l) >>> 1).toNat =
      (if (l >>> 1).toNat ≤ nPi then (l >>> 1).toNat else (l >>> 1).toNat + shift) ∧
    ((shiftLit nPi shift l) &&& 1) = (l &&& 1) := by
  have hb := AigGrind.u32_and1_lt2 l
  have h32 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ hb) _) hfit
  unfold shiftLit
  by_cases hle : (l >>> 1).toNat ≤ nPi
  · simp only [hle, ↓reduceIte, and_self]
  · simp only [hle, ↓reduceIte]
    exact ⟨AigGrind.u32_ofNat_two_mul_add_bit_lsr1 _ _ hb h32,
      AigGrind.u32_ofNat_two_mul_add_bit_and1 _ l h32⟩

private theorem shiftLit_lt {a s b : Nat} {l : UInt32}
    (hl : (l >>> 1).toNat < a + 1 + b) (hfit : 2 * (a + b + s) + 1 < 2 ^ 32) :
    ((shiftLit a s l) >>> 1).toNat < a + 1 + (b + s) := by
  have hle := Nat.lt_succ_iff.mp (Nat.add_right_comm a 1 b ▸ hl)
  rw [(shiftLit_parts a s l (shiftLit_fit_bound hle hfit)).1]
  by_cases hpi : (l >>> 1).toNat ≤ a
  · simp only [hpi, ↓reduceIte]
    exact Nat.lt_of_lt_of_le hl (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  · simp only [hpi, ↓reduceIte]
    rw [Nat.add_right_comm a 1 (b + s)]
    exact Nat.lt_succ_iff.mpr (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right hle s)

private theorem shiftedMerge_props {g0 g1 : Aig}
    (mkGate : UInt32 × UInt32 → UInt32 × UInt32)
    (hgate : ∀ p,
      let s1 := shiftLit g0.A g0.nodes.size p.1; let s2 := shiftLit g0.A g0.nodes.size p.2
      mkGate p = (s1, s2) ∨ mkGate p = (s2, s1))
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hA : g0.A = g1.A)
    (h32 : 2 * (g0.A + g0.nodes.size + g1.nodes.size) + 1 < 2 ^ 32) :
    let gM : Aig := { A := g0.A, nodes := g0.nodes ++ g1.nodes.map mkGate }
    g0 ≤ gM ∧ gM.Wf ∧ (∀ (ρ : Nat → Bool) {l : UInt32},
      (l >>> 1).toNat < g1.A + 1 + g1.nodes.size →
      gM.evalLit ρ (shiftLit g0.A g0.nodes.size l) = g1.evalLit ρ l) := by
  intro gM
  have hgMsz : gM.nodes.size = g0.nodes.size + g1.nodes.size := by
    dsimp only [gM]; rw [Array.size_append, Array.size_map]
  have hext : g0 ≤ gM := ⟨rfl, Array.size_append ▸ Nat.le_add_right _ _, fun i hi => by
    have hiM : i < (g0.nodes ++ g1.nodes.map mkGate).size :=
      Array.size_append ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
    rw [Array.getElem?_eq_getElem hiM, Array.getElem_append_left hi]⟩
  have hwfM : gM.Wf := fun i hi => by
    rw [hgMsz] at hi
    by_cases hlt : i < g0.nodes.size
    · dsimp only [gM]; rw [Array.getElem_append_left hlt]; exact hwf0 i hlt
    · have hge := Nat.le_of_not_lt hlt
      have hk : i - g0.nodes.size < g1.nodes.size := Nat.sub_lt_left_of_lt_add hge hi
      have hfan := hwf1 (i - g0.nodes.size) hk
      have hbd : ∀ l : UInt32, (l >>> 1).toNat < g1.A + 1 + (i - g0.nodes.size) →
          ((shiftLit g0.A g0.nodes.size l) >>> 1).toNat < g0.A + 1 + i := fun l hl => by
        have h := shiftLit_lt (hA ▸ hl) (shiftLit_fit_bound
          (Nat.add_le_add_left (Nat.le_of_lt hk) g0.A) (Nat.add_right_comm .. ▸ h32))
        rwa [Nat.sub_add_cancel hge] at h
      dsimp only [gM]; rw [Array.getElem_append_right hge, Array.getElem_map]
      rcases hgate g1.nodes[i - g0.nodes.size] with hmk | hmk <;> rw [hmk]
      · exact ⟨hbd _ hfan.1, hbd _ hfan.2⟩
      · exact ⟨hbd _ hfan.2, hbd _ hfan.1⟩
  have hfit32 : 2 * (g1.A + g1.nodes.size + g0.nodes.size) + 1 < 2 ^ 32 := by
    rwa [← hA, Nat.add_right_comm]
  have hevLit : ∀ (ρ : Nat → Bool) (n : Nat), n < g1.A + 1 + g1.nodes.size →
      ∀ (l : UInt32), (l >>> 1).toNat = n →
      gM.evalLit ρ (shiftLit g0.A g0.nodes.size l) = g1.evalLit ρ l := by
    intro ρ n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn l hln
      have hn' : (l >>> 1).toNat < g1.A + g1.nodes.size + 1 :=
        Nat.lt_of_lt_of_eq (hln ▸ hn) (Nat.add_right_comm g1.A 1 g1.nodes.size)
      have hp := shiftLit_parts g0.A g0.nodes.size l (shiftLit_fit_bound
        (Nat.le_of_lt_succ hn') hfit32)
      dsimp only [Aig.evalLit]; rw [hp.1, hp.2, hln]
      by_cases h0 : n = 0
      · subst h0
        simp only [Nat.zero_le, ↓reduceIte, Aig.evalNode_zero]
      · by_cases hpi : n ≤ g0.A
        · simp only [hpi, ↓reduceIte]
          rw [Aig.evalNode_atom gM ρ (Nat.pos_of_ne_zero h0) hpi,
            Aig.evalNode_atom g1 ρ (Nat.pos_of_ne_zero h0) (hA ▸ hpi)]
        · simp only [hpi, ↓reduceIte]
          have hgt : g0.A + 1 ≤ n := Nat.lt_of_not_le hpi; let idx := n - (g0.A + 1)
          have hidx : idx < g1.nodes.size := Nat.sub_lt_left_of_lt_add hgt (hA ▸ hn)
          have hnEq : g0.A + 1 + idx = n := Nat.add_sub_of_le hgt
          have hidxM : g0.nodes.size + idx < gM.nodes.size :=
            hgMsz ▸ Nat.add_lt_add_left hidx g0.nodes.size
          have hshEq : n + g0.nodes.size = gM.A + 1 + (g0.nodes.size + idx) := by
            rw [← hnEq, Nat.add_assoc, Nat.add_comm idx g0.nodes.size]
          have hrhs : g1.evalNode ρ n =
              (g1.evalLit ρ (g1.nodes[idx]'hidx).1 && g1.evalLit ρ (g1.nodes[idx]'hidx).2) := by
            have hn1 : g1.A + 1 + idx = n := hA ▸ hnEq
            rw [← hn1]
            exact Aig.evalNode_gate hwf1 ρ hidx
          rw [hshEq, Aig.evalNode_gate hwfM ρ hidxM, hrhs]
          simp only [gM, Array.getElem_append_right (Nat.le_add_right _ _), Array.getElem_map,
            Nat.add_sub_cancel_left]
          have h1 := Nat.lt_of_lt_of_eq (hwf1 idx hidx).1 (hA ▸ hnEq)
          have h2 := Nat.lt_of_lt_of_eq (hwf1 idx hidx).2 (hA ▸ hnEq)
          rcases hgate (g1.nodes[idx]'hidx) with hmk | hmk <;> rw [hmk]
          · rw [ih _ h1 (Nat.lt_trans h1 hn) _ rfl, ih _ h2 (Nat.lt_trans h2 hn) _ rfl]
          · rw [ih _ h2 (Nat.lt_trans h2 hn) _ rfl, ih _ h1 (Nat.lt_trans h1 hn) _ rfl,
              Bool.and_comm]
  exact ⟨hext, hwfM, fun ρ {l} hl => hevLit ρ _ hl l rfl⟩

public theorem mergeMiterAig_wf {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes) :
    (mergeMiterAig g0 g1).Wf :=
  (shiftedMerge_props _ (fun _ => .inl rfl) hwf0 hwf1 hA (u32_fit_merge hbd)).2.1

public theorem mergeMiterProb_wf {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hA : g0.A = g1.A)
    (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (hne : 1 ≤ outs0.length) (hle : outs0.length ≤ cecMaxOut) (hlen : outs0.length = outs1.length)
    (ho0 : ∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (ho1 : ∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) :
    ProbWf (mergeMiterProb g0 outs0 g1 outs1) := by
  have hzipLen : (mergeMiterProb g0 outs0 g1 outs1).outs.length = outs0.length := by
    dsimp only [mergeMiterProb]; rw [List.length_zip, List.length_map, hlen, Nat.min_self]
  have hnodes : (mergeMiterProb g0 outs0 g1 outs1).orig.A + 1 +
      (mergeMiterProb g0 outs0 g1 outs1).orig.nodes.size < cecMaxNodes := by
    dsimp only [mergeMiterProb, mergeMiterAig]
    rw [Array.size_append, Array.size_map, ← Nat.add_assoc]; exact hbd
  refine ⟨mergeMiterAig_wf hwf0 hwf1 hA hbd, hnodes, hzipLen ▸ hne, hzipLen ▸ hle, fun q hq => ?_⟩
  rcases List.mem_iff_getElem.mp hq with ⟨k, hk, rfl⟩
  have hk0 : k < outs0.length := hzipLen ▸ hk
  have hk1 : k < outs1.length := hlen ▸ hk0
  have h1s := shiftLit_lt (hA ▸ ho1 _ (List.getElem_mem hk1))
    (Nat.add_right_comm g0.A g1.nodes.size g0.nodes.size ▸ u32_fit_merge hbd)
  rw [Nat.add_comm g1.nodes.size g0.nodes.size] at h1s
  simp only [mergeMiterProb, mergeMiterAig, Array.size_append, Array.size_map, List.getElem_zip,
    List.getElem_map]
  exact ⟨Nat.lt_of_lt_of_le (ho0 _ (List.getElem_mem hk0))
    (Nat.add_le_add_left (Nat.le_add_right _ _) _), h1s⟩

public theorem mergeMiterAig_evalLit_right {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (ρ : Nat → Bool) {l : UInt32} (hl : (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) :
    (mergeMiterAig g0 g1).evalLit ρ (shiftLit g0.A g0.nodes.size l) = g1.evalLit ρ l :=
  (shiftedMerge_props _ (fun _ => .inl rfl) hwf0 hwf1 hA (u32_fit_merge hbd)).2.2 ρ hl

public theorem mergeMiter_equiv {g0 g1 : Aig} {outs0 outs1 : List UInt32}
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
    (fun _ => .inl rfl) hwf0 hwf1 hA (u32_fit_merge hbd)
  intro ρ i hi
  have hi1 : i < outs1.length := hlen ▸ hi
  have hiZ : i < (outs0.zip (outs1.map (shiftLit g0.A g0.nodes.size))).length := by
    rw [List.length_zip, List.length_map, hlen, Nat.min_self]; exact hi1
  have heq := hm ρ (outs0[i], shiftLit g0.A g0.nodes.size outs1[i]) <| by
    dsimp only [mergeMiterProb, CecProb.toMiter]
    exact List.mem_iff_getElem.mpr ⟨i, hiZ, by rw [List.getElem_zip, List.getElem_map]⟩
  dsimp only [mergeMiterProb, CecProb.toMiter] at heq; unfold mergeMiterAig at heq
  rwa [Aig.evalLit_extend_node (ρ := ρ) hext (ho0 _ (List.getElem_mem hi)),
    hevR ρ (ho1 _ (List.getElem_mem hi1))] at heq

public theorem elim_checkMergePairWf {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (h : checkMergePairWf g0 outs0 g1 outs1 = true) :
    g0.Wf ∧ g1.Wf ∧ g0.A = g1.A ∧
      g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes ∧
      1 ≤ outs0.length ∧ outs0.length ≤ cecMaxOut ∧ outs0.length = outs1.length ∧
      (∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size) ∧
      (∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) := by
  unfold checkMergePairWf at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, ho1⟩
  rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨h2, ho0⟩
  rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨h3, hlen⟩
  rcases Bool.and_eq_true _ _ |>.mp h3 with ⟨h4, hle⟩
  rcases Bool.and_eq_true _ _ |>.mp h4 with ⟨h5, hne⟩
  rcases Bool.and_eq_true _ _ |>.mp h5 with ⟨h6, hbd⟩
  rcases Bool.and_eq_true _ _ |>.mp h6 with ⟨h7, hA⟩
  rcases Bool.and_eq_true _ _ |>.mp h7 with ⟨h0, h1'⟩
  exact ⟨aigWf_of_checkAigWf h0, aigWf_of_checkAigWf h1', beq_iff_eq.mp hA,
    of_decide_eq_true hbd, of_decide_eq_true hne, of_decide_eq_true hle, beq_iff_eq.mp hlen,
    fun l hl => of_decide_eq_true (List.all_eq_true.mp ho0 l hl),
    fun l hl => of_decide_eq_true (List.all_eq_true.mp ho1 l hl)⟩

/-- Exact atom-valuation agreement between `Cec.Netlist.encodeEnv` and `AigerSeq.aigEnv`. -/
public theorem encodeEnv_eq_aigEnv (nl : ElabNetlist)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    encodeEnv nl inp st = AigerSeq.aigEnv inp st := by
  funext n; cases n with
  | zero => rfl
  | succ k =>
    dsimp only [encodeEnv, AigerSeq.aigEnv]
    simp only [beq_false_of_ne (Nat.succ_ne_zero k), Bool.false_eq_true, ↓reduceIte,
      Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    by_cases h1 : k < nl.piIds.size
    · have h1' : 1 ≤ k + 1 ∧ k + 1 ≤ nl.piIds.size := ⟨Nat.succ_pos k, h1⟩
      simp only [h1, h1', and_self, ↓reduceDIte]
    · have hge : nl.piIds.size ≤ k := Nat.le_of_not_lt h1
      have hnot1 : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ nl.piIds.size) := fun h => h1 h.2
      simp only [h1, hnot1, ↓reduceDIte]
      by_cases h2 : k - nl.piIds.size < nl.flops.size
      · have h2' : nl.piIds.size + 1 ≤ k + 1 ∧ k + 1 ≤ nl.piIds.size + nl.flops.size :=
          ⟨Nat.succ_le_succ hge,
            Nat.add_comm _ nl.piIds.size ▸ Nat.sub_add_cancel hge ▸ Nat.add_lt_add_right h2 _⟩
        simp only [h2, h2', and_self, ↓reduceDIte]
      · have hnot2 : ¬ (nl.piIds.size + 1 ≤ k + 1 ∧ k + 1 ≤ nl.piIds.size + nl.flops.size) :=
          fun h => h2 (Nat.sub_lt_left_of_lt_add hge h.2)
        simp only [h2, hnot2, ↓reduceDIte]

public theorem evalComb_getD_eq_evalCombBits (g : AigerSeq) (inp : Bits g.I) (j : Fin g.O) :
    (g.evalComb fun k => if hk : k < g.I then inp ⟨k, hk⟩ else false).getD j.val false =
      evalCombBits g inp j := by
  have hlen : (g.evalComb fun k => if hk : k < g.I then inp ⟨k, hk⟩ else false).length = g.O := by
    unfold AigerSeq.evalComb; exact List.length_ofFn
  rw [list_getD_eq_getElem (hlen.symm ▸ j.isLt)]
  simp only [AigerSeq.evalComb, List.getElem_ofFn, evalCombBits]
  have hfn : (fun i : Fin g.I => if hk : i.val < g.I then inp ⟨i.val, hk⟩ else false) = inp :=
    funext fun i => by simp only [i.isLt, ↓reduceDIte]
  rw [hfn]

/-! ## 3. Zero-Axiom Kernel FRAIG Bridges (`BvFraigVerify.verifyCecFraig`, `<= std3`) -/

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

private theorem aigEnv_zero_reg {I1 L1 I2 L2 : Nat}
    (hI : I1 = I2) (hL1 : L1 = 0) (hL2 : L2 = 0)
    (inp : Bits I2) (st1 : Bits L1) (st2 : Bits L2) :
    AigerSeq.aigEnv (Bits.cast hI.symm inp) st1 = AigerSeq.aigEnv inp st2 := by
  subst hI hL1 hL2; rw [show st1 = st2 from funext fun i => i.elim0]; rfl

private theorem regCorr_cast_both {I1 I2 L1 L1' L2 L2' : Nat} {rm : RMap}
    (hL1 : L1 = L1') (hL2 : L2 = L2')
    {hrm : rm.Wf I1 L1 L2} {hrm' : rm.Wf I2 L1' L2'}
    {sG : Bits L1} {sI : Bits L2}
    (h : (rm.toRegCorr L1' L2' hrm').Rel (Bits.cast hL1 sG) (Bits.cast hL2 sI)) :
    (rm.toRegCorr L1 L2 hrm).Rel sG sI := by
  subst hL1 hL2; exact h

private theorem wordComb_aig_bit_eq {In Out : List Nat}
    (m : WordCombModule In Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g) (ins : BitVecs In) (j : Fin Out.sum) :
    g.toAig.evalLit (AigerSeq.aigEnv (packBits ins) (Bits.zero 0)) (g.outs.getD j.val 0) =
      packBits (m.evalComb ins) j := by
  obtain ⟨hI', hL', hO', hev⟩ := compileWordToAigSeq_eval_eq m hwf hc
  have hj := congrFun (hev ins ()).2 (j.cast hO'.symm)
  dsimp only [WordModule.evalComb, WordModule.step, Bits.cast, AigerSeq.evalLit,
    Fin.val_cast] at hj ⊢
  rwa [aigEnv_zero_reg hI' (hL'.trans List.sum_nil) rfl _ _ (Bits.zero 0)] at hj

private theorem wordComb_miter_bit_eq {In Out : List Nat}
    (m : WordCombModule In Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {aig2 : Aig} {outs2 : List UInt32}
    (hchk : checkMergePairWf g.toAig g.outs.toList aig2 outs2 = true)
    (hm : MiterEquiv (mergeMiterProb g.toAig g.outs.toList aig2 outs2).toMiter)
    (ins : BitVecs In) (j : Fin Out.sum) :
    ∃ (hj2 : j.val < outs2.length),
      aig2.evalLit (AigerSeq.aigEnv (packBits ins) (Bits.zero 0)) outs2[j.val] =
        packBits (m.evalComb ins) j := by
  obtain ⟨hw0, hw1, hA, hbd, _, _, hlen, ho0, ho1⟩ := elim_checkMergePairWf hchk
  obtain ⟨hgWf, _, _, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  have hjG : j.val < g.outs.size := by rw [hgWf.outs_sz, hOg]; exact j.isLt
  have hj2 : j.val < outs2.length := by rw [← hlen, Array.length_toList]; exact hjG
  have hmbit := mergeMiter_equiv hw0 hw1 hA hbd hlen ho0 ho1 hm
    (AigerSeq.aigEnv (packBits ins) (Bits.zero 0)) j.val (Array.length_toList.symm ▸ hjG)
  rw [Array.getElem_toList, ← AigGrind.aig_array_getD_eq_getElem hjG,
    wordComb_aig_bit_eq m hwf hc ins j] at hmbit
  exact ⟨hj2, hmbit.symm⟩

private theorem verifyMergeMiter_sound {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    {fuel : Nat} {steps : List FraigStep}
    (hchk : checkMergePairWf g0 outs0 g1 outs1 = true)
    (hver : verifyCecFraig fuel (mergeMiterProb g0 outs0 g1 outs1) steps = true) :
    MiterEquiv (mergeMiterProb g0 outs0 g1 outs1).toMiter := by
  obtain ⟨hw0, hw1, hA, hbd, hne, hle, hlen, ho0, ho1⟩ := elim_checkMergePairWf hchk
  exact verifyCecFraig_sound (mergeMiterProb_wf hw0 hw1 hA hbd hne hle hlen ho0 ho1) hver

/-- Pure `<= std3` combinational equivalence of two `WordCombModule`s via `verifyCecFraig`. -/
public theorem wordComb_eq_of_fraig {In Out : List Nat}
    (m1 m2 : WordCombModule In Out) (hwf1 : m1.checkWf = true) (hwf2 : m2.checkWf = true)
    {g1 g2 : AigerSeq}
    (hc1 : compileWordToAigSeq m1 = some g1) (hc2 : compileWordToAigSeq m2 = some g2)
    (hchk : checkMergePairWf g1.toAig g1.outs.toList g2.toAig g2.outs.toList = true)
    (fuel : Nat) (steps : List FraigStep)
    (hver : verifyCecFraig fuel
      (mergeMiterProb g1.toAig g1.outs.toList g2.toAig g2.outs.toList) steps = true) :
    ∀ ins : BitVecs In, m1.evalComb ins = m2.evalComb ins := by
  have hm := verifyMergeMiter_sound hchk hver
  obtain ⟨hg2, _, _, hO2, _, _⟩ := compileWordToAigSeq_sound m2 hwf2 hc2
  intro ins; apply packBits_injective; funext j
  obtain ⟨_, hmbit⟩ := wordComb_miter_bit_eq m1 hwf1 hc1 hchk hm ins j
  have hj2' : j.val < g2.outs.size := by rw [hg2.outs_sz, hO2]; exact j.isLt
  rw [Array.getElem_toList, ← AigGrind.aig_array_getD_eq_getElem hj2',
    wordComb_aig_bit_eq m2 hwf2 hc2 ins j] at hmbit
  exact hmbit.symm

/-- Pure `<= std3` sequential `TraceEquiv` between two `WordModule`s via `verifyCecFraig`
on `buildStepMiterProb` (under arbitrary `RMap`). -/
public theorem wordSeq_traceEquiv_of_fraig {In Reg1 Reg2 Out : List Nat}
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
public theorem wordSeq_traceEquiv_from_reset_of_fraig {In Reg1 Reg2 Out : List Nat}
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
  apply packBits_injective; rw [packBits_unpackBits]; funext j
  obtain ⟨hjNs, hmbit⟩ := wordComb_miter_bit_eq m hwf hc hchk hm ins j
  have hnlOut := hOutOk (Bits.cast hIn.symm (packBits ins)) st (j.cast hOut.symm)
  rw [Fin.val_cast, encodeEnv_eq_aigEnv, aigEnv_zero_reg hIn hReg rfl _ _ (Bits.zero 0),
    AigGrind.aig_array_getD_eq_getElem (Array.length_toList ▸ hjNs)] at hnlOut
  dsimp only [Bits.cast]
  change evalNetlistOut nl (Bits.cast hIn.symm (packBits ins)) st (j.cast hOut.symm) = _
  rw [← hnlOut, ← Array.getElem_toList]; exact hmbit

/-- Combinational equivalence between `WordCombModule` and any elaborated structural netlist `nl`
from `MiterEquiv` on `mergeMiterProb` (`Cec.Netlist.lowerElabToAig_sound`, `<= std3`). -/
public theorem wordComb_eq_elabNetlist_of_miterEquiv {In Out : List Nat}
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
public theorem wordComb_eq_elabNetlist_of_fraig {In Out : List Nat}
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
        m.evalComb ins :=
  wordComb_eq_elabNetlist_of_miterEquiv m hwf hc hnlWf hlow hIn hReg hOut hchk
    (verifyMergeMiter_sound hchk hver)

/-- Zero-axiom (`<= std3`) combinational equivalence directly via `Cec.Netlist.lower_step_sound`
from a parsed structural `NetlistModule` (`lowerNetlist vmod lib = .ok lc`). -/
public theorem wordComb_eq_loweredNetlist_of_fraig {In Out : List Nat}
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
        (evalNetlistOut lc.elabNet (Bits.cast hIn.symm (packBits ins)) st)) = m.evalComb ins :=
  wordComb_step_core m hwf hc hIn hReg hOut
    (fun i s j => congrFun ((lower_step_sound vmod lib lc hlow).2.2 i s) j)
    hchk (verifyMergeMiter_sound hchk hver)

private theorem array_append_getElem_left {a b : Array UInt32} {j : Nat} (hj : j < a.size)
    (h : j < (a.toList ++ b.toList).length) : (a.toList ++ b.toList)[j]'h = a.getD j 0 := by
  rw [List.getElem_append_left (Array.length_toList.symm ▸ hj),
    AigGrind.aig_array_getD_eq_getElem hj]; rfl

private theorem array_append_getElem_right {a b : Array UInt32} {n i : Nat}
    (hn : a.size = n) (hi : i < b.size) (h : n + i < (a.toList ++ b.toList).length) :
    (a.toList ++ b.toList)[n + i]'h = b.getD i 0 := by
  subst hn
  have hle : a.toList.length ≤ a.size + i := Array.length_toList ▸ Nat.le_add_right a.size i
  rw [List.getElem_append_right hle, AigGrind.aig_array_getD_eq_getElem hi]
  dsimp only [Array.getElem_toList]
  congr 1; rw [Array.length_toList, Nat.add_sub_cancel_left]

private theorem wordSeq_toSeqCircuit_next {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) :
    (m.toSeqCircuit []).nextState (packBits ins) (packBits regs) =
      packBits (m.step ins regs).1 := by
  dsimp only [WordModule.toSeqCircuit]; rw [unpackBits_packBits, unpackBits_packBits]

private theorem wordSeq_toSeqCircuit_out {In Reg Out : List Nat} (m : WordModule In Reg Out)
    (ins : BitVecs In) (regs : BitVecs Reg) :
    (m.toSeqCircuit []).outFn (packBits ins) (packBits regs) = packBits (m.step ins regs).2 := by
  dsimp only [WordModule.toSeqCircuit]; rw [unpackBits_packBits, unpackBits_packBits]

private theorem wordSeq_step_bits {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g : AigerSeq} (hc : compileWordToAigSeq m = some g)
    {nl : ElabNetlist} {aig : Aig} {nextLits outLits : Array UInt32}
    (hIn : nl.piIds.size = In.sum) (hReg : nl.flops.size = Reg.sum)
    (hOut : nl.poSigs.size = Out.sum)
    (hOutSz : outLits.size = nl.poSigs.size) (hNextSz : nextLits.size = nl.flops.size)
    (hchk : checkMergePairWf g.toAig (g.outs.toList ++ g.latchNext.toList)
      aig (outLits.toList ++ nextLits.toList) = true)
    (hm : MiterEquiv (mergeMiterProb g.toAig (g.outs.toList ++ g.latchNext.toList)
      aig (outLits.toList ++ nextLits.toList)).toMiter)
    (inp : Bits In.sum) (st : Bits Reg.sum) :
    let circ := mkElabSeqCircuit nl aig nextLits outLits
    Bits.cast hReg (circ.nextState (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)) =
      (m.toSeqCircuit []).nextState inp st ∧
    Bits.cast hOut (circ.outFn (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st)) =
      (m.toSeqCircuit []).outFn inp st := by
  intro circ
  have hw := elim_checkMergePairWf hchk
  have heq := mergeMiter_equiv hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.2.2.1
    hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2 hm
  have hcs := compileWordToAigSeq_sound m hwf hc
  have he := compileWordToAigSeq_eval_eq m hwf hc
  rcases he with ⟨hI', hL', hO', hev⟩
  have hρ : encodeEnv nl (Bits.cast hIn.symm inp) (Bits.cast hReg.symm st) =
      AigerSeq.aigEnv (Bits.cast hI'.symm inp) (Bits.cast hL'.symm st) := by
    rw [encodeEnv_eq_aigEnv, aigEnv_cast_eq hIn hReg, aigEnv_cast_eq hI' hL']
  have hEval := hev (unpackBits inp) (unpackBits st)
  rw [packBits_unpackBits, packBits_unpackBits] at hEval
  constructor
  · funext i
    have hi1 := congrFun hEval.1 (i.cast hL'.symm)
    have hlt : Out.sum + i.val < (g.outs.toList ++ g.latchNext.toList).length := by
      rw [List.length_append, Array.length_toList, Array.length_toList,
        hcs.1.outs_sz, hcs.2.2.2.1, hcs.1.latchNext_sz, hcs.2.2.1]
      exact Nat.add_lt_add_left i.isLt Out.sum
    have hmbit := heq (AigerSeq.aigEnv (Bits.cast hI'.symm inp) (Bits.cast hL'.symm st))
      (Out.sum + i.val) hlt
    rw [array_append_getElem_right (hcs.1.outs_sz.trans hcs.2.2.2.1)
          (by rw [hcs.1.latchNext_sz, hcs.2.2.1]; exact i.isLt),
        array_append_getElem_right (hOutSz.trans hOut) (by rw [hNextSz, hReg]; exact i.isLt)]
      at hmbit
    dsimp only [circ, mkElabSeqCircuit, WordModule.toSeqCircuit, WordModule.step, Bits.cast]
      at hi1 ⊢
    rw [fin_cast_symm_self] at hi1
    change aig.evalLit _ (nextLits.getD i.val 0) = _
    rw [hρ, ← hi1]; exact hmbit.symm
  · funext j
    have hj1 := congrFun hEval.2 (j.cast hO'.symm)
    have hjO : j.val < g.outs.size := by rw [hcs.1.outs_sz, hcs.2.2.2.1]; exact j.isLt
    have hmbit := heq (AigerSeq.aigEnv (Bits.cast hI'.symm inp) (Bits.cast hL'.symm st)) j.val
      (List.length_append ▸
        Nat.lt_of_lt_of_le (Array.length_toList ▸ hjO) (Nat.le_add_right _ _))
    rw [array_append_getElem_left hjO,
        array_append_getElem_left (by rw [hOutSz, hOut]; exact j.isLt)] at hmbit
    dsimp only [circ, mkElabSeqCircuit, WordModule.toSeqCircuit, WordModule.step, Bits.cast]
      at hj1 ⊢
    rw [fin_cast_symm_self] at hj1
    change aig.evalLit _ (outLits.getD j.val 0) = _
    rw [hρ, ← hj1]; exact hmbit.symm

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
  have hStepBits := wordSeq_step_bits m hwf hc hIn hReg hOut hOutSz hNextSz hchk hm
  have hStepMiter : StepMiterHolds (m.toSeqCircuit []) circ hIn hOut
      (fun sG sI => Bits.cast hReg sI = sG) (fun _ _ => True) := fun inp sG sI _ _ hR _ => by
    have hsI := (Bits.cast_eq_iff hReg sI sG).mp hR; subst hsI
    exact ⟨(hStepBits inp sG).2, (hStepBits inp sG).1, trivial⟩
  refine ⟨fun ins regs => ?_, fun sG0 sI0 hG hI hR0 tr hAG hAI t =>
      simStep_implies_traceEquiv hStepMiter sG0 sI0 hG hI ⟨hR0, trivial⟩ tr hAG hAI t,
    fun s0 tr k => ?_⟩
  · have hsb := hStepBits (packBits ins) (packBits regs)
    refine ⟨?_, ?_⟩ <;> (apply packBits_injective; rw [packBits_unpackBits])
    · exact (congrArg (Bits.cast hReg) (funext fun _ => hNextOk _ _ _)).symm.trans
        (hsb.1.trans (wordSeq_toSeqCircuit_next m ins regs))
    · exact (congrArg (Bits.cast hOut) (funext fun _ => hOutOk _ _ _)).symm.trans
        (hsb.2.trans (wordSeq_toSeqCircuit_out m ins regs))
  · have hStInv : ∀ t, Bits.cast hReg (Cec.Seq.stateAt circ (Bits.cast hReg.symm (packBits s0))
        (fun j => Bits.cast hIn.symm (packBits (tr j))) t) = packBits (m.stepN s0 tr t) := by
      intro t; induction t with
      | zero => funext _; rfl
      | succ t ih =>
        change Bits.cast hReg (circ.nextState _ _) = packBits (m.step (tr t) (m.stepN s0 tr t)).1
        rw [(Bits.cast_eq_iff hReg _ _).mp ih]
        exact (hStepBits _ _).1.trans (wordSeq_toSeqCircuit_next m _ _)
    refine ⟨by rw [hStInv k, unpackBits_packBits], ?_⟩
    change unpackBits (Bits.cast hOut (circ.outFn _ _)) = _
    rw [(Bits.cast_eq_iff hReg _ _).mp (hStInv k)]
    exact (congrArg unpackBits ((hStepBits _ _).2.trans (wordSeq_toSeqCircuit_out m _ _))).trans
      (unpackBits_packBits _)

/-- Zero-axiom (`<= std3`) sequential step & cycle-for-cycle `TraceEquiv` between a `WordModule`
and an elaborated structural gate-level netlist (`Cec.Netlist.lowerElabToAig_sound`), closed by
`BvFraigVerify.verifyCecFraig`. -/
public theorem wordSeq_traceEquiv_elabNetlist_of_fraig {In Reg Out : List Nat}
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
        (fun t => Bits.cast hIn.symm (packBits (tr t))) k).2) = (m.runTrace s0 tr k).2) :=
  have hsound := lowerElabToAig_sound hnlWf hlow
  wordSeq_step_core m hwf hc hIn hReg hOut hOutSz hNextSz hsound.2.1 hsound.2.2 hchk
    (verifyMergeMiter_sound hchk hver)

/-- Zero-axiom (`<= std3`) sequential step & `TraceEquiv` via `Cec.Netlist.lower_step_sound`
from a parsed structural `NetlistModule` (`lowerNetlist vmod lib = .ok lc`). -/
public theorem wordSeq_traceEquiv_loweredNetlist_of_fraig {In Reg Out : List Nat}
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
  have hsound := lower_step_sound vmod lib lc hlow
  let hCore := wordSeq_step_core m hwf hc hIn hReg hOut hOutSz hNextSz
    (fun inp st i => congrFun (hsound.2.1 inp st) i)
    (fun inp st j => congrFun (hsound.2.2 inp st) j)
    hchk (verifyMergeMiter_sound hchk hver)
  ⟨hCore.1, hCore.2.1⟩

/-- Alias for `wordSeq_traceEquiv_loweredNetlist_of_fraig`. -/
public theorem wordSeq_eq_loweredNetlist_of_fraig {In Reg Out : List Nat}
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

private theorem bits_zero_vacuous {L : Nat} (hL : L = 0) {P : Fin L → Prop} (i : Fin L) : P i := by
  subst hL; exact i.elim0

private theorem parseRMap_nil_piConsts {I L0 L1 : Nat} {rm : RMap}
    (hRm : parseRMap [] I L0 L1 = some rm) : rm.piConsts = [] := by
  dsimp only [parseRMap] at hRm
  cases h : (L0 == L1) with
  | false => rw [h] at hRm; cases hRm
  | true => rw [h] at hRm; cases Option.some.inj hRm; rfl

/-- Lift any `CEC2` acceptance (`∃ p', parseCecProb probBs = some p' ∧ MiterEquiv p'.toMiter`)
on `encodeCecProbOf (buildStepMiterProb g0 g1 rm)` to `TraceEquiv` between `m : WordModule` and
`g1 : AigerSeq`. -/
public theorem wordSeq_traceEquiv_of_cecAccept {In Reg Out : List Nat}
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
  rw [hsb, parseCecProb_encodeCecProbOf (buildStepMiterProb_wf hg0 hg1 hrm hp)] at hp'
  cases Option.some.inj hp'
  obtain ⟨hIeq, hOeq⟩ := buildStepMiterProb_io hp
  refine ⟨hIeq.symm.trans hI0, hOeq.symm.trans hO0, by rwa [hI0, hL0] at hrm,
    traceEquiv_eq_both (hcirc0 rm.piConsts) rfl (fun _ _ => regCorr_cast_both _ rfl)
      (aigPair_stepMiter_implies_traceEquiv hg0 hg1 hrm hp hIeq.symm hOeq.symm hmeq)⟩

/-- `CecFrontDoor` combinational (`L = 0`) bridge: symbolically eliminates gold AIGER parsing via
`parseAigerSeq_encodeAigerSeq` and connects `m : WordCombModule` to raw impl AIGER bytes `aig1Bs`
(zero kernel parsing of `aig1Bs`!). -/
public theorem wordComb_eq_parsedAig_of_fdAccept {In Out : List Nat}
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
  have hcs := compileWordToAigSeq_sound m hwf hc
  rcases hfd with ⟨ga, g1, rm, _, hrm, hR⟩
  have hPa := hR.1
  rw [parseAigerSeq_encodeAigerSeq hcs.1 (hcs.2.2.2.1.symm ▸ hO32)] at hPa
  cases Option.some.inj hPa
  have hP1 := hR.2.1
  have hpiNil := parseRMap_nil_piConsts hR.2.2.1
  have hIeq := hR.2.2.2.2.1
  have hOeq := hR.2.2.2.2.2.1
  rcases hR.2.2.2.2.2.2 with ⟨_, _, hTe⟩
  refine ⟨g1, hP1, hIeq.symm.trans hcs.2.1, hOeq.symm.trans hcs.2.2.2.1, fun hL1 ins => ?_⟩
  have h0 := hTe (Bits.zero g0.L) (Bits.zero g1.L)
    (bits_zero_vacuous (hcs.2.2.1.trans List.sum_nil)) (bits_zero_vacuous hL1)
    ⟨bits_zero_vacuous hL1, trivial⟩ (fun _ => Bits.cast hcs.2.1.symm (packBits ins))
    (fun _ _ hc' => absurd (hpiNil ▸ hc') List.not_mem_nil)
    (fun _ _ hc' => absurd (hpiNil ▸ hc') List.not_mem_nil) 0
  apply packBits_injective; rw [packBits_unpackBits]; funext j
  have h0j := congrFun h0 (j.cast hcs.2.2.2.1.symm)
  dsimp only [Cec.Seq.runTrace, Cec.Seq.stateAt, AigerSeq.toSeqCircuit, Bits.cast,
    AigerSeq.evalLit, Fin.val_cast] at h0j
  rw [aigEnv_zero_reg hcs.2.1 (hcs.2.2.1.trans List.sum_nil) rfl _ _ (Bits.zero 0)] at h0j
  change g1.toAig.evalLit (AigerSeq.aigEnv (Bits.cast (hIeq.symm.trans hcs.2.1).symm (packBits ins))
      (Bits.zero g1.L)) (g1.outs.getD j.val 0) = _
  exact h0j.trans (wordComb_aig_bit_eq m hwf hc ins j)

private theorem parseRMap_encodeRMapFull_aig {g0 : AigerSeq} {rm rm' : RMap} {L1 L1' : Nat}
    (hg0 : g0.Wf) (hrmWf : rm.Wf g0.I g0.L L1)
    (hL1 : L1 < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32)
    (hRm : parseRMap (encodeRMapFull rm) g0.I g0.L L1' = some rm') :
    L1' = L1 ∧ rm' = rm := by
  have hIL : g0.I + g0.L ≤ aigerMaxM := Nat.le_trans (Nat.le_add_right _ _) hg0.m_le
  have hround := parseRMap_encodeRMapFull hrmWf
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hIL) aigerMaxM_le_u32)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hIL) aigerMaxM_le_rmapMax) hL1 hNP
  have hL1eq : L1' = L1 := by
    dsimp only [parseRMap] at hRm hround
    have hne : (encodeRMapFull rm).isEmpty = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hRm hround
    cases hrd : rd32List (encodeRMapFull rm) 4 0 #[] with
    | none => rw [hrd] at hRm; cases hRm
    | some p =>
      rw [hrd] at hRm hround; dsimp only at hRm hround
      split at hRm
      · next hc1 =>
        split at hround
        · next hc2 =>
          rcases Bool.and_eq_true _ _ |>.mp hc1 with ⟨hc1a, _⟩
          rcases Bool.and_eq_true _ _ |>.mp hc1a with ⟨_, hc1b⟩
          rcases Bool.and_eq_true _ _ |>.mp hc2 with ⟨hc2a, _⟩
          rcases Bool.and_eq_true _ _ |>.mp hc2a with ⟨_, hc2b⟩
          exact (beq_iff_eq.mp hc1b).symm.trans (beq_iff_eq.mp hc2b)
        · cases hround
      · cases hRm
  subst hL1eq; exact ⟨rfl, Option.some.inj (hRm.symm.trans hround)⟩

/-- `CecFrontDoor` sequential (`RMAP1`) bridge: symbolically eliminates BOTH gold AIGER and
`RMAP1` parsing via `parseAigerSeq_encodeAigerSeq` + `parseRMap_encodeRMapFull` and delivers
`TraceEquiv` between `m : WordModule` and parsed impl AIGER bytes `aig1Bs`. -/
public theorem wordSeq_traceEquiv_parsedAig_of_fdAccept {In Reg Out : List Nat}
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
  have hcs := compileWordToAigSeq_sound m hwf hc
  rcases hfd with ⟨ga, g1, rm', _, hrm', hR⟩
  have hPa := hR.1
  rw [parseAigerSeq_encodeAigerSeq hcs.1 (hcs.2.2.2.1.symm ▸ hO32)] at hPa
  cases Option.some.inj hPa
  have hRm := parseRMap_encodeRMapFull_aig hcs.1
    (hcs.2.1.symm ▸ hcs.2.2.1.symm ▸ hrmWf) hL1 hNP hR.2.2.1
  rcases hR.2.2.2.2.2.2 with ⟨_, _, hTe⟩
  cases hRm.2
  exact ⟨g1, hR.2.1, hRm.1, hR.2.2.2.2.1.symm.trans hcs.2.1, hR.2.2.2.2.2.1.symm.trans hcs.2.2.2.1,
    traceEquiv_eq_both (hcs.2.2.2.2.2 rm.piConsts) rfl (fun _ _ => regCorr_cast_both _ rfl) hTe⟩

/-- `CecFrontDoor19` bridge (`Aiger19` + `ResetCompat` → `TraceEquiv` from reset): symbolically
eliminates `parseAiger19 (encodeAigerSeq g0)` and `parseRMap (encodeRMapFull rm)` and lifts via
`Aiger19.traceEquiv_from_reset` to `TraceEquiv` with NO initial-state correspondence hypothesis! -/
public theorem wordSeq_traceEquiv_from_reset_of_fd19Accept {In Reg Out : List Nat}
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
  have hcs := compileWordToAigSeq_sound m hwf hc
  rcases hfd19 with ⟨h0, h1, rm', _, hrm', hR⟩
  have hP0 := hR.1
  rw [parseAiger19_encodeAigerSeq hcs.1 (hcs.2.2.2.1.symm ▸ hO32)] at hP0
  cases Option.some.inj hP0
  have hR4 := hR.2.2.2.2
  have hRm := parseRMap_encodeRMapFull_aig hcs.1
    (hcs.2.1.symm ▸ hcs.2.2.1.symm ▸ hrmWf) hL1 hNP hR4.1
  rcases hR4.2.2.2.2.2 with ⟨_, _, hTe⟩
  cases hRm.2
  exact ⟨h1, hR.2.1, hR.2.2.2.1, hR4.2.1, hR4.2.2.2.1.symm.trans hcs.2.1,
    hR4.2.2.2.2.1.symm.trans hcs.2.2.2.1,
    traceEquiv_eq_both (hcs.2.2.2.2.2 rm.piConsts) rfl (fun _ _ _ => trivial)
      (traceEquiv_from_reset hrm' hR4.2.1 hTe)⟩

/-! ## 6. `Arisca` (`SPEC_MITER` & Unsigned Multiplier) Bridges -/

private theorem boolListToNat_bits (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    (BitVec.ofNat xs.length (boolListToNat xs)).getLsbD i = xs[i] := by
  induction xs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons b rest ih =>
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    cases i with
    | zero =>
      cases b
      · dsimp only [boolListToNat]
        rw [Bool.toNat_false, Nat.zero_add, Nat.testBit_zero, Nat.mul_mod_right]; rfl
      · dsimp only [boolListToNat]
        rw [Bool.toNat_true, Nat.add_comm 1, Nat.testBit_zero, Nat.mul_add_mod]; rfl
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hdiv : (b.toNat + 2 * boolListToNat rest) / 2 = boolListToNat rest := by
        cases b
        · rw [Bool.toNat_false, Nat.zero_add, Nat.mul_div_right _ Nat.zero_lt_two]
        · rw [Bool.toNat_true, Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.zero_add]
      dsimp only [boolListToNat]
      rw [Nat.testBit_succ, hdiv]
      have hih := ih k hk
      rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and] at hih
      exact hih

private theorem boolList_eq_of_bv_eq {w : Nat} {xs ys : List Bool}
    (hx : xs.length = w) (hy : ys.length = w)
    (hbv : BitVec.ofNat w (boolListToNat xs) = BitVec.ofNat w (boolListToNat ys)) : xs = ys :=
  List.ext_getElem (hx.trans hy.symm) fun i hi1 hi2 => by
    have h1 := boolListToNat_bits xs i hi1; have h2 := boolListToNat_bits ys i hi2
    rw [hx] at h1; rw [hy] at h2; rw [← h1, ← h2, hbv]

private theorem buildAriscaMiterAiger_outs_bd {g0 g1 : AigerSeq}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hI : g0.I = g1.I) (hL0 : g0.L = 0) (hL1 : g1.L = 0)
    (hMax : g0.I + g0.A + g1.A ≤ aigerMaxM) :
    ∀ j (hj : j < (g0.outs ++ g1.outs.map (shiftLit g0.I g0.A)).size),
      (g0.outs ++ g1.outs.map (shiftLit g0.I g0.A))[j].toNat ≤
        2 * (g0.I + 0 + (g0.A + g1.A)) + 1 := by
  intro j hj; rw [Array.size_append, Array.size_map] at hj
  by_cases hj0 : j < g0.outs.size
  · have h := AigGrind.u32_lsr1_le_of_toNat_le (hwf0.outs_bd j hj0)
    unfold AigerSeq.M at h; rw [hL0] at h; rw [Array.getElem_append_left hj0]
    exact AigGrind.litWf_toNat_le
      (Nat.lt_succ_of_le (Nat.le_trans h (Nat.add_le_add_left (Nat.le_add_right _ _) _)))
  · have hge := Nat.le_of_not_lt hj0
    have h := AigGrind.u32_lsr1_le_of_toNat_le
      (hwf1.outs_bd (j - g0.outs.size) (Nat.sub_lt_left_of_lt_add hge hj))
    unfold AigerSeq.M at h; rw [hL1, ← hI, Nat.add_zero] at h
    have hlt := shiftLit_lt (a := g0.I) (s := g0.A) (b := g1.A)
      (by rw [Nat.add_right_comm]; exact Nat.lt_succ_of_le h)
      (u32_fit_of_le_aigerMaxM (Nat.add_right_comm g0.I g1.A g0.A ▸ hMax))
    rw [Array.getElem_append_right hge, Array.getElem_map]
    rw [Nat.add_comm g1.A g0.A, Nat.add_right_comm g0.I 1 (g0.A + g1.A)] at hlt
    exact AigGrind.litWf_toNat_le (Nat.lt_of_lt_of_eq hlt (by rw [Nat.add_zero]))

private theorem buildAriscaMiterAiger_spec_core {g0 g1 : AigerSeq}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hI : g0.I = g1.I) (hL0 : g0.L = 0) (hL1 : g1.L = 0)
    (hO : g0.O = g1.O) (hMax : g0.I + g0.A + g1.A ≤ aigerMaxM) :
    let mkGate : UInt32 × UInt32 → UInt32 × UInt32 := fun g =>
      let s1 := shiftLit g0.I g0.A g.1; let s0 := shiftLit g0.I g0.A g.2
      if s1 > s0 then (s0, s1) else (s1, s0)
    let gM : AigerSeq := {
      I := g0.I, L := 0, O := g0.O + g1.O, A := g0.A + g1.A, latchNext := #[], latchReset := #[],
      outs := g0.outs ++ g1.outs.map (shiftLit g0.I g0.A), ands := g0.ands ++ g1.ands.map mkGate }
    gM.Wf ∧ gM.L = 0 ∧ gM.I = g0.I ∧ g0.I = g1.I ∧ g0.L = 0 ∧ g1.L = 0 ∧
    g0.O = g1.O ∧ gM.O = g0.O + g0.O ∧
    (∀ iv : Nat → Bool, gM.evalComb iv = g0.evalComb iv ++ g1.evalComb iv) := by
  intro mkGate gM
  have hg0A : g0.toAig.A = g0.I := by dsimp only [AigerSeq.toAig]; rw [hL0, Nat.add_zero]
  have hg1A : g1.toAig.A = g1.I := by dsimp only [AigerSeq.toAig]; rw [hL1, Nat.add_zero]
  have hg0N : g0.toAig.nodes.size = g0.A := hwf0.ands_sz
  have hg1N : g1.toAig.nodes.size = g1.A := hwf1.ands_sz
  have hsh := shiftedMerge_props mkGate (fun g => by
      dsimp only [mkGate]; rw [hg0A, hg0N]; split
      · exact .inr rfl
      · exact .inl rfl)
    (AigerSeq.toAig_wf hwf0) (AigerSeq.toAig_wf hwf1) (hg0A.trans (hI.trans hg1A.symm))
    (u32_fit_of_le_aigerMaxM (by rwa [hg0A, hg0N, hg1N]))
  have htoAigEq : gM.toAig =
      { A := g0.toAig.A, nodes := g0.toAig.nodes ++ g1.toAig.nodes.map mkGate } := by
    dsimp only [AigerSeq.toAig, gM]; rw [hL0]
  have hext0 : g0.toAig ≤ gM.toAig := htoAigEq.symm ▸ hsh.1
  have hwfAigM : gM.toAig.Wf := htoAigEq.symm ▸ hsh.2.1
  have hevR := htoAigEq.symm ▸ hsh.2.2
  have hwfM : gM.Wf := by
    refine ⟨by dsimp only [AigerSeq.M, gM]; rw [Nat.add_zero, ← Nat.add_assoc]; exact hMax,
      rfl, rfl,
      by dsimp only [gM]; rw [Array.size_append, Array.size_map, hwf0.outs_sz, hwf1.outs_sz],
      by dsimp only [gM]; rw [Array.size_append, Array.size_map, hwf0.ands_sz, hwf1.ands_sz],
      (fun _ hi => absurd hi (Nat.not_lt_zero _)),
      buildAriscaMiterAiger_outs_bd hwf0 hwf1 hI hL0 hL1 hMax, fun j hj => ?_⟩
    have hwfJ := hwfAigM j hj
    dsimp only [AigerSeq.toAig, gM] at hwfJ ⊢
    rw [Nat.add_zero] at hwfJ ⊢
    refine ⟨hwfJ.1, hwfJ.2, ?_⟩
    by_cases hj0 : j < g0.ands.size
    · rw [Array.getElem_append_left hj0]; exact (hwf0.ands_wf j hj0).2.2
    · rw [Array.getElem_append_right (Nat.le_of_not_lt hj0), Array.getElem_map]
      dsimp only [mkGate]
      split
      · next hgt => exact Nat.le_of_lt hgt
      · next hng => exact Nat.le_of_not_lt hng
  refine ⟨hwfM, rfl, rfl, hI, hL0, hL1, hO, congrArg (g0.O + ·) hO.symm, fun iv => ?_⟩
  have hlenM : (gM.evalComb iv).length = (g0.evalComb iv ++ g1.evalComb iv).length := by
    dsimp only [AigerSeq.evalComb, gM]
    rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn]
  apply List.ext_getElem hlenM
  intro j hj1 _
  let ρM := AigerSeq.aigEnv (fun i : Fin g0.I => iv i.val) (Bits.zero 0)
  have hρ0 : AigerSeq.aigEnv (fun i : Fin g0.I => iv i.val) (Bits.zero g0.L) = ρM :=
    aigEnv_zero_reg rfl hL0 rfl (fun i => iv i.val) _ _
  have hρ1 : AigerSeq.aigEnv (fun i : Fin g1.I => iv i.val) (Bits.zero g1.L) = ρM :=
    aigEnv_zero_reg hI.symm hL1 rfl (fun i => iv i.val) _ _
  have hj1' : j < g0.O + g1.O := by
    dsimp only [AigerSeq.evalComb, gM] at hj1; rwa [List.length_ofFn] at hj1
  have hjM : j < gM.outs.size := by
    dsimp only [gM]; rw [Array.size_append, Array.size_map, hwf0.outs_sz, hwf1.outs_sz]
    exact hj1'
  by_cases hj0 : j < g0.O
  · have hj0s : j < g0.outs.size := hwf0.outs_sz ▸ hj0
    rw [List.getElem_append_left
      (by dsimp only [AigerSeq.evalComb]; rw [List.length_ofFn]; exact hj0)]
    simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit, hρ0, ρM,
      AigGrind.aig_array_getD_eq_getElem hjM, AigGrind.aig_array_getD_eq_getElem hj0s,
      gM, Array.getElem_append_left hj0s]
    have hbd0 := AigGrind.u32_lsr1_le_of_toNat_le (hwf0.outs_bd j hj0s)
    rw [AigerSeq.M, hL0, Nat.add_zero] at hbd0
    exact Aig.evalLit_extend_node hext0
      (by rw [hg0A, hg0N, Nat.add_right_comm]; exact Nat.lt_succ_of_le hbd0)
  · have hgeO := Nat.le_of_not_lt hj0
    have hj1s : j - g0.O < g1.outs.size := hwf1.outs_sz ▸ Nat.sub_lt_left_of_lt_add hgeO hj1'
    rw [List.getElem_append_right
      (by dsimp only [AigerSeq.evalComb]; rw [List.length_ofFn]; exact hgeO)]
    simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit, List.length_ofFn,
      hρ1, ρM, AigGrind.aig_array_getD_eq_getElem hjM,
      AigGrind.aig_array_getD_eq_getElem hj1s, gM,
      Array.getElem_append_right (hwf0.outs_sz ▸ hgeO), Array.getElem_map, hwf0.outs_sz]
    have hbd1 := AigGrind.u32_lsr1_le_of_toNat_le (hwf1.outs_bd (j - g0.O) hj1s)
    rw [AigerSeq.M, hL1, Nat.add_zero] at hbd1; rw [hg0A, hg0N] at hevR
    exact hevR _ (by rw [hg1A, hg1N, Nat.add_right_comm]; exact Nat.lt_succ_of_le hbd1)

/-- Well-formedness and output agreement of `buildAriscaMiterAiger`. -/
public theorem buildAriscaMiterAiger_spec {g0 g1 gM : AigerSeq} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hm : buildAriscaMiterAiger g0 g1 = some gM) :
    gM.Wf ∧ gM.L = 0 ∧ gM.I = g0.I ∧ g0.I = g1.I ∧ g0.L = 0 ∧ g1.L = 0 ∧
    g0.O = g1.O ∧ gM.O = g0.O + g0.O ∧
    (∀ iv : Nat → Bool, gM.evalComb iv = g0.evalComb iv ++ g1.evalComb iv) := by
  unfold buildAriscaMiterAiger at hm
  cases hcond : (g0.I == g1.I && g0.L == 0 && g1.L == 0 && g0.O == g1.O &&
      decide (g0.I + g0.A + g1.A ≤ aigerMaxM))
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hm; cases hm
  · simp only [hcond, ↓reduceIte] at hm
    rcases Bool.and_eq_true _ _ |>.mp hcond with ⟨hc1, hMax'⟩
    rcases Bool.and_eq_true _ _ |>.mp hc1 with ⟨hc2, hO'⟩
    rcases Bool.and_eq_true _ _ |>.mp hc2 with ⟨hc3, hL1'⟩
    rcases Bool.and_eq_true _ _ |>.mp hc3 with ⟨hI', hL0'⟩
    cases Option.some.inj hm
    exact buildAriscaMiterAiger_spec_core hwf0 hwf1 (beq_iff_eq.mp hI') (beq_iff_eq.mp hL0')
      (beq_iff_eq.mp hL1') (beq_iff_eq.mp hO') (of_decide_eq_true hMax')

private theorem iv_of_bits_cast {I W : Nat} (hI : W = I) (b : Bits W) :
    (fun k => if hk : k < I then Bits.cast hI b ⟨k, hk⟩ else false) =
    (fun k => if hk : k < W then b ⟨k, hk⟩ else false) := by subst hI; rfl

private theorem evalComb_cast_getD {g : AigerSeq} {W : Nat} (hI : W = g.I) (b : Bits W)
    (j : Fin g.O) :
    (g.evalComb fun k => if hk : k < W then b ⟨k, hk⟩ else false).getD j.val false =
      evalCombBits g (Bits.cast hI b) j := by
  rw [← iv_of_bits_cast hI b, evalComb_getD_eq_evalCombBits]

/-- `Arisca` `SPEC_MITER` (`spec = 2#32`) bridge for arbitrary combinational `WordCombModule` specs
(including signed, unsigned, and mixed-width multipliers up to 128 bits): symbolically eliminates
`Arisca.parseAig` via `arisca_parseAig_encodeAigerSeq`! -/
public theorem wordComb_eq_of_ariscaMiter {In : List Nat} {w : Nat}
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
  have hcs := compileWordToAigSeq_sound m hwf hc
  have hms := buildAriscaMiterAiger_spec hcs.1 hg1 hm
  have hO0w : g0.O = w := by rw [hcs.2.2.2.1, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hO1w : g1.O = w := hms.2.2.2.2.2.2.1.symm.trans hO0w
  have hI1 : g1.I = In.sum := hms.2.2.2.1.symm.trans hcs.2.1
  rcases har with ⟨ga, hPa, hProp⟩
  rw [arisca_parseAig_encodeAigerSeq hms.1 hms.2.1 (by
      rw [hms.2.2.2.2.2.2.2.1, hO0w]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add hw hw) (by decide))] at hPa
  cases Option.some.inj hPa
  dsimp only [ariscaCircuitProp] at hProp
  simp only [↓reduceIte] at hProp
  have hHalf : gM.toArisca.outs.length / 2 = w := by
    dsimp only [AigerSeq.toArisca]
    rw [List.length_map, Array.length_toList, hms.1.outs_sz, hms.2.2.2.2.2.2.2.1, hO0w,
      ← Nat.two_mul, Nat.mul_div_right _ Nat.zero_lt_two]
  refine ⟨hI1, hO1w, fun ins => ?_⟩
  let iv : Nat → Bool := fun k => if hk : k < In.sum then packBits ins ⟨k, hk⟩ else false
  have hSliceEq := hProp.2.2.2 iv
  have hLen0 : (g0.evalComb iv).length = w := by
    dsimp only [AigerSeq.evalComb]; rw [List.length_ofFn, hO0w]
  have hLen1 : (g1.evalComb iv).length = w := by
    dsimp only [AigerSeq.evalComb]; rw [List.length_ofFn, hO1w]
  rw [hHalf, toArisca_outSlice gM hms.1 hms.2.1 iv 0 w, toArisca_outSlice gM hms.1 hms.2.1 iv w w,
    hms.2.2.2.2.2.2.2.2 iv, List.drop_zero, ← hLen0, List.take_left, List.drop_left, hLen0, ← hLen1,
    List.take_length, hLen1] at hSliceEq
  apply packBits_injective; rw [packBits_unpackBits]; funext j
  have hjw : j.val < w := Nat.lt_of_lt_of_eq j.isLt (Nat.add_zero w)
  have hbitEq := congrArg (fun xs : List Bool => xs.getD j.val false)
    (boolList_eq_of_bv_eq hLen0 hLen1 hSliceEq)
  change evalCombBits g1 (Bits.cast hI1.symm (packBits ins)) (j.cast hO1w.symm) = _
  rw [show j.cast hO1w.symm = ⟨j.val, hO1w ▸ hjw⟩ from rfl,
    ← evalComb_cast_getD (g := g1) hI1.symm (packBits ins) ⟨j.val, hO1w ▸ hjw⟩, ← hbitEq,
    evalComb_cast_getD (g := g0) hcs.2.1.symm (packBits ins) ⟨j.val, hO0w ▸ hjw⟩, evalCombBits]
  dsimp only [AigerSeq.evalLit]
  rw [aigEnv_zero_reg hcs.2.1 hcs.2.2.1 rfl _ _ (Bits.zero 0)]
  exact wordComb_aig_bit_eq m hwf hc ins j

private theorem inWordL_false_range' (n : Nat) (iv : Nat → Bool) (off : Nat) (k s : Nat) :
    Arisca.inWordL false n iv off (List.range' s k) =
      ((2 ^ s : Nat) : Int) *
        ((bitsToNat k fun i : Fin k => iv (off + s + i.val) : Nat) : Int) := by
  induction k generalizing s with
  | zero =>
    dsimp only [List.range', Arisca.inWordL, bitsToNat]
    rw [Int.natCast_zero, Int.mul_zero]
  | succ k ih =>
    rw [List.range'_succ]
    dsimp only [Arisca.inWordL, bitsToNat]
    rw [ih (s + 1)]
    have hidx : (fun i : Fin k => iv (off + (s + 1) + i.val)) =
        (fun i : Fin k => iv (off + s + (i.val + 1))) :=
      funext fun i => congrArg iv
        (by rw [← Nat.add_assoc off s 1, Nat.add_assoc, Nat.add_comm 1 i.val])
    rw [Nat.add_zero, Nat.pow_succ, hidx]
    rcases Bool.eq_false_or_eq_true (iv (off + s)) with hb | hb
    · simp only [Nat.add_zero, hb, Bool.false_eq_true, false_and, ↓reduceIte, Bool.toNat_true,
        Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.natCast_pow,
        show ((2 : Nat) : Int) = 2 from rfl]
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
    · simp only [Nat.add_zero, hb, Bool.false_eq_true, false_and, ↓reduceIte, Bool.toNat_false,
        Nat.zero_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_zero,
        Int.mul_zero, Int.zero_add, show ((2 : Nat) : Int) = 2 from rfl]
      rw [Int.mul_assoc]

private theorem inWord_false_bv {w : Nat} (iv : Nat → Bool) (off : Nat) (v : BitVec w)
    (h : ∀ j < w, iv (off + j) = v.getLsbD j) :
    Arisca.inWord false w iv off = (v.toNat : Int) := by
  unfold Arisca.inWord
  rw [List.range_eq_range', inWordL_false_range' w iv off w 0,
    show (fun i : Fin w => iv (off + 0 + i.val)) = (fun i : Fin w => v.getLsbD i.val) from
      funext fun i => by rw [Nat.add_zero]; exact h i.val i.isLt,
    bitsToNat_getLsbD, Nat.pow_zero, Int.natCast_one, Int.one_mul]

private theorem packBits_pair_lo {w : Nat} (a b : BitVec w) {j : Nat} (hj : j < w)
    (h : j < ([w, w] : List Nat).sum) :
    packBits (ws := [w, w]) (a, b, ()) ⟨j, h⟩ = a.getLsbD j := by
  dsimp only [packBits]; simp only [hj, ↓reduceDIte]

private theorem packBits_pair_hi {w : Nat} (a b : BitVec w) {j : Nat} (hj : j < w)
    (h : w + j < ([w, w] : List Nat).sum) :
    packBits (ws := [w, w]) (a, b, ()) ⟨w + j, h⟩ = b.getLsbD j := by
  dsimp only [packBits]
  simp only [Nat.not_lt_of_ge (Nat.le_add_right w j), ↓reduceDIte, Nat.add_sub_cancel_left, hj]

private theorem packBits_single_eq {w : Nat} (v : BitVec w) (j : Fin ([w] : List Nat).sum)
    (hjw : j.val < w) :
    packBits (ws := [w]) (v, ()) j = v.getLsbD j.val := by
  dsimp only [packBits]; simp only [hjw, ↓reduceDIte]

/-- Direct `Arisca` unsigned-multiplier (`spec = 0#32`) bridge (zero miter needed!):
proves that any combinational `AigerSeq` certified with `ariscaCircuitProp 0#32 g.toArisca`
computes exact `BitVec` unsigned multiplication `(a.setWidth outW * b.setWidth outW, ())`. -/
public theorem wordMul_eq_of_ariscaUnsigned {w outW : Nat} {g : AigerSeq}
    (hwf : g.Wf) (hL : g.L = 0) (hI : g.I = w + w) (hO : g.O = outW)
    (har : ariscaCircuitProp 0#32 g.toArisca) :
    ∀ (a b : BitVec w),
      unpackBits (ws := [outW]) (Bits.cast hO
        (evalCombBits g (Bits.cast
          (show ([w, w] : List Nat).sum = g.I from
            (congrArg (w + ·) (Nat.add_zero w)).trans hI.symm)
          (packBits (ws := [w, w]) (a, b, ()))))) =
        (a.setWidth outW * b.setWidth outW, ()) := by
  dsimp only [ariscaCircuitProp] at har
  simp only [show (0#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte] at har
  have hsum : ([w, w] : List Nat).sum = w + w := congrArg (w + ·) (Nat.add_zero w)
  let hsumI : ([w, w] : List Nat).sum = g.I := (congrArg (w + ·) (Nat.add_zero w)).trans hI.symm
  have hOutsLen : g.toArisca.outs.length = outW := by
    dsimp only [AigerSeq.toArisca]; rw [List.length_map, Array.length_toList, hwf.outs_sz, hO]
  have hHalfI : g.toArisca.I / 2 = w := by
    dsimp only [AigerSeq.toArisca]; rw [hI, ← Nat.two_mul, Nat.mul_div_right _ Nat.zero_lt_two]
  have hofInt : ∀ x : BitVec w, BitVec.ofInt outW (x.toNat : Int) = x.setWidth outW := fun x =>
    BitVec.eq_of_toNat_eq <| by
      rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, ← Int.natCast_emod, Int.toNat_natCast]
  intro a b
  let iv : Nat → Bool := fun k =>
    if hk : k < w + w then packBits (ws := [w, w]) (a, b, ()) ⟨k, hsum.symm ▸ hk⟩ else false
  have hWord := har.2 iv
  rw [toArisca_outWord g hwf hL iv, hOutsLen, hHalfI,
    show decide ((0#32 : BitVec 32) = 1#32) = false from rfl,
    inWord_false_bv iv 0 a fun j hj => by
      have hj2 : j < w + w := Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
      dsimp only [iv]; rw [Nat.zero_add]; simp only [hj2, ↓reduceDIte]
      exact packBits_pair_lo a b hj _,
    inWord_false_bv iv w b fun j hj => by
      have hj2 : w + j < w + w := Nat.add_lt_add_left hj w
      dsimp only [iv]; simp only [hj2, ↓reduceDIte]
      exact packBits_pair_hi a b hj _,
    hofInt a, hofInt b] at hWord
  apply packBits_injective; rw [packBits_unpackBits]; funext j
  have hjo : j.val < outW := Nat.lt_of_lt_of_eq j.isLt (Nat.add_zero outW)
  have h1 := evalComb_getD_eq_evalCombBits g
    (Bits.cast hsumI (packBits (ws := [w, w]) (a, b, ()))) ⟨j.val, hO ▸ hjo⟩
  have hivEq : (fun k => if hk : k < g.I then
      Bits.cast hsumI (packBits (ws := [w, w]) (a, b, ())) ⟨k, hk⟩ else false) = iv := by
    rw [iv_of_bits_cast hsumI]
    funext k
    by_cases hk : k < w + w
    · have hk' : k < ([w, w] : List Nat).sum := hsum.symm ▸ hk
      dsimp only [iv]; simp only [hk, hk', ↓reduceDIte]
    · have hk' : ¬ (k < ([w, w] : List Nat).sum) := hsum.symm ▸ hk
      dsimp only [iv]; simp only [hk, hk', ↓reduceDIte]
  rw [hivEq] at h1
  have hlenC : (g.evalComb iv).length = outW := by
    dsimp only [AigerSeq.evalComb]; rw [List.length_ofFn, hO]
  have hbit := boolListToNat_bits (g.evalComb iv) j.val (hlenC.symm ▸ hjo)
  change evalCombBits g (Bits.cast hsumI (packBits (ws := [w, w]) (a, b, ()))) ⟨j.val, hO ▸ hjo⟩ = _
  rw [← h1, list_getD_eq_getElem (hlenC.symm ▸ hjo), ← hbit, packBits_single_eq _ j hjo,
    ← hWord, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, hlenC]

end LeanQbe.T.Examples.Quartz.Backend
