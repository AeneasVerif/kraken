/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.AriscaBridge
public import LeanQbe.T.Examples.Quartz.Backend.PdrBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Cec.Seq.SelfComp

/-!
# Quartz Hardware Constant-Time Self-Composition Bridge (`Quartz.Backend.SelfCompBridge`)

Bridges combinational and sequential Quartz circuits (`QCombModule`, `QSeqModule`) with
explicit `(publicInMask, secretInMask, publicOutMask)` security partitions through
`Quartz.Backend.{Flatten, Bitblast, CecBridge}` directly into `Cec.Seq.SelfCompAig`
(`Cec.Seq.SelfComp`), proving `<= std3` end-to-end theorems that:
- Self-composition equivalence / UNSAT on the lowered AIG establishes typed Quartz
  constant-time noninterference (`∀ pub sec₁ sec₂, pubOut (Q.eval pub sec₁) = ...`)
  for combinational modules, unbounded sequential traces (`∀ t : Nat`), inductive
  2-copy relational invariants (`InvAig` + `selfCompMiterWithInv`), and finite `k`-step
  sequential unrollings (`qseqUnrollComb`).
- Concrete `MiterNonEquiv` / `checkMiterCexBool` counterexamples decode cleanly to
  Quartz secret-dependent leak witnesses (`SelfCompLeak`).
- Composition with `QuartzCec` (`quartzComb_eq_netlist`, `quartzComb_eq_loweredNetlist`,
  `quartzSeq_traceEquiv_netlist`, `quartzSeq_traceEquiv_loweredNetlist`) and arbitrary
  functional equivalence bridges automatically transfers constant-time noninterference
  onto structural gate-level netlists (`ElabNetlist`, `LoweredCircuit`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Security Partitions (`QCombSecPartition`, `QSeqSecPartition`) & Helpers -/

/-- Merge public and secret bit vectors according to explicit `(pubMask, secMask)` masks:
bits with `pubMask i = true` come from `pub`, remaining bits with `secMask i = true` come
from `sec`, and unmasked bits default to `false`. -/
def mergePubSecBits {n : Nat} (pubMask secMask : Fin n → Bool) (pub sec : Bits n) : Bits n :=
  fun i =>
    if pubMask i then pub i
    else if secMask i then sec i
    else false

/-- Override only bits marked by `secMask` using `sec`, preserving all other bits from `base`. -/
def overrideSecretBits {n : Nat} (secMask : Fin n → Bool) (base sec : Bits n) : Bits n :=
  fun i => if secMask i then sec i else base i

/-- Product-type bit mask combining left (`A`) and right (`B`) masks aligned with
`(QType.pair A B).pack` (`B` in low bits, `A` in high bits). -/
def pairBitMask {A B : QType} (mA : Fin A.size → Bool) (mB : Fin B.size → Bool) :
    Fin (QType.pair A B).size → Bool :=
  fun i =>
    if h : i.val < B.size then mB ⟨i.val, h⟩
    else mA ⟨i.val - B.size, by
      have hi := i.isLt
      simp only [QType.size] at hi
      omega⟩

/-- Explicit security partition for a combinational Quartz circuit `QCombModule In Out`. -/
structure QCombSecPartition (In Out : QType) where
  publicInMask : Fin In.size → Bool
  secretInMask : Fin In.size → Bool
  publicOutMask : Fin Out.size → Bool

namespace QCombSecPartition

/-- Convenience constructor where `secretInMask` is the complement of `publicInMask`. -/
def ofMasks {In Out : QType} (publicInMask : Fin In.size → Bool)
    (publicOutMask : Fin Out.size → Bool) : QCombSecPartition In Out where
  publicInMask := publicInMask
  secretInMask := fun i => !publicInMask i
  publicOutMask := publicOutMask

/-- Partition where `In = .pair PubIn SecIn` (MSB is public, LSB is secret). -/
def pubSecPair (PubIn SecIn Out : QType) (publicOutMask : Fin Out.size → Bool) :
    QCombSecPartition (.pair PubIn SecIn) Out :=
  ofMasks (pairBitMask (fun _ => true) (fun _ => false)) publicOutMask

/-- Disjointness of `publicInMask` and `secretInMask`. -/
def disjointInputs {In Out : QType} (p : QCombSecPartition In Out) : Prop :=
  ∀ i : Fin In.size, ¬ (p.publicInMask i = true ∧ p.secretInMask i = true)

/-- Completeness of `(publicInMask, secretInMask)` input coverage. -/
def coversInputs {In Out : QType} (p : QCombSecPartition In Out) : Prop :=
  ∀ i : Fin In.size, p.publicInMask i = true ∨ p.secretInMask i = true

/-- Combine typed `pub` and `sec` values according to `publicInMask` and `secretInMask`. -/
def mergeInputs {In Out : QType} (p : QCombSecPartition In Out) (pub sec : In.interp) :
    In.interp :=
  qtypeOfBits In (mergePubSecBits p.publicInMask p.secretInMask
    (qtypeToBits In pub) (qtypeToBits In sec))

/-- Replace secret-marked bits of `base` with those of `sec`. -/
def overrideSecret {In Out : QType} (p : QCombSecPartition In Out) (base sec : In.interp) :
    In.interp :=
  qtypeOfBits In (overrideSecretBits p.secretInMask
    (qtypeToBits In base) (qtypeToBits In sec))

/-- Project `y : Out.interp` onto its observable `publicOutMask` bits (zeroing others). -/
def maskPubOut {In Out : QType} (p : QCombSecPartition In Out) (y : Out.interp) : Out.interp :=
  qtypeOfBits Out (maskOut p.publicOutMask (qtypeToBits Out y))

/-- Bitwise agreement on `publicInMask`. -/
def agreeOnPubIn {In Out : QType} (p : QCombSecPartition In Out) (x0 x1 : In.interp) : Prop :=
  AgreeOn p.publicInMask (qtypeToBits In x0) (qtypeToBits In x1)

/-- Bitwise agreement on `publicOutMask`. -/
def agreeOnPubOut {In Out : QType} (p : QCombSecPartition In Out) (y0 y1 : Out.interp) : Prop :=
  AgreeOn p.publicOutMask (qtypeToBits Out y0) (qtypeToBits Out y1)

/-- Convert to `Cec.Seq.SecPartition` on the combinational flattened `WordModule`. -/
def toSecPartition {In Out : QType} (p : QCombSecPartition In Out)
    (q : QCombModule In Out) : SecPartition q.flatten.toSeqCircuit where
  pubPI := fun i => p.publicInMask ⟨i.val, by
    have hi := i.isLt
    change i.val < In.size + 0 at hi
    omega⟩
  obsPO := fun j => p.publicOutMask ⟨j.val, by
    have hj := j.isLt
    change j.val < Out.size + 0 at hj
    omega⟩
  pubReg := fun _ => false
  pubAssume := fun _ _ => True

end QCombSecPartition

/-- Explicit security partition for a sequential Quartz circuit `QSeqModule In State Out`. -/
structure QSeqSecPartition (In State Out : QType) where
  publicInMask : Fin In.size → Bool
  secretInMask : Fin In.size → Bool
  publicOutMask : Fin Out.size → Bool
  pubRegMask : Fin State.size → Bool

namespace QSeqSecPartition

/-- Convenience constructor where `secretInMask` complements `publicInMask`. -/
def ofMasks {In State Out : QType} (publicInMask : Fin In.size → Bool)
    (publicOutMask : Fin Out.size → Bool) (pubRegMask : Fin State.size → Bool) :
    QSeqSecPartition In State Out where
  publicInMask := publicInMask
  secretInMask := fun i => !publicInMask i
  publicOutMask := publicOutMask
  pubRegMask := pubRegMask

/-- Underlying `QSecPartition` for `QuartzCec`. -/
def toQSecPartition {In State Out : QType} (p : QSeqSecPartition In State Out) :
    QSecPartition In State Out where
  pubPI := p.publicInMask
  obsPO := p.publicOutMask
  pubReg := p.pubRegMask

/-- Underlying combinational slice partition `(publicInMask, secretInMask, publicOutMask)`. -/
def toCombPartition {In State Out : QType} (p : QSeqSecPartition In State Out) :
    QCombSecPartition In Out where
  publicInMask := p.publicInMask
  secretInMask := p.secretInMask
  publicOutMask := p.publicOutMask

/-- Lower directly to `Cec.Seq.SecPartition ((flattenQSeq m).toSeqCircuit [])`. -/
abbrev toSecPartition {In State Out : QType} (p : QSeqSecPartition In State Out)
    (m : QSeqModule In State Out) : SecPartition (flattenQSeq m).toSeqCircuit :=
  p.toQSecPartition.toSecPartition m

/-- Lower onto any bit-compatible `SeqCircuit` (e.g., `mkElabSeqCircuit`, `lc.toSeqCircuit`). -/
def toCircuitSecPartition {In State Out : QType} (p : QSeqSecPartition In State Out)
    (circ : SeqCircuit) (hIn : circ.nIn = In.size) (hReg : circ.nReg = State.size)
    (hOut : circ.nOut = Out.size) : SecPartition circ where
  pubPI := fun i => p.publicInMask (Fin.cast hIn i)
  obsPO := fun j => p.publicOutMask (Fin.cast hOut j)
  pubReg := fun r => p.pubRegMask (Fin.cast hReg r)
  pubAssume := fun _ _ => True

/-- Merge typed `pub` and `sec` inputs along `(publicInMask, secretInMask)`. -/
def mergeInputs {In State Out : QType} (p : QSeqSecPartition In State Out)
    (pub sec : In.interp) : In.interp :=
  p.toCombPartition.mergeInputs pub sec

/-- Zero out non-public output bits of `y : Out.interp`. -/
def maskPubOut {In State Out : QType} (p : QSeqSecPartition In State Out)
    (y : Out.interp) : Out.interp :=
  p.toCombPartition.maskPubOut y

/-- Bitwise agreement on `pubRegMask`. -/
def agreeOnPubReg {In State Out : QType} (p : QSeqSecPartition In State Out)
    (s0 s1 : State.interp) : Prop :=
  AgreeOn p.pubRegMask (qtypeToBits State s0) (qtypeToBits State s1)

end QSeqSecPartition

/-! ## 2. Constant-Time / Noninterference Specifications -/

/-- Agreement-based combinational constant-time specification: any two inputs agreeing on
`publicInMask` yield outputs agreeing on `publicOutMask`. -/
def QuartzCombAgreeNonInterference {In Out : QType} (q : QCombModule In Out)
    (p : QCombSecPartition In Out) : Prop :=
  ∀ x0 x1 : In.interp, p.agreeOnPubIn x0 x1 → p.agreeOnPubOut (q.eval x0) (q.eval x1)

/-- Mask-merged combinational constant-time specification: for any public part `pub` and
arbitrary secret parts `sec1`, `sec2`, observable outputs coincide identically. -/
def QuartzCombNonInterference {In Out : QType} (q : QCombModule In Out)
    (p : QCombSecPartition In Out) : Prop :=
  ∀ pub sec1 sec2 : In.interp,
    p.maskPubOut (q.eval (p.mergeInputs pub sec1)) =
      p.maskPubOut (q.eval (p.mergeInputs pub sec2))

/-- Bounded `K`-step sequential constant-time specification under `QSeqSecPartition`. -/
def QuartzSeqTraceNonInterferenceK {In State Out : QType} (m : QSeqModule In State Out)
    (p : QSeqSecPartition In State Out) (K : Nat) : Prop :=
  ∀ s0 s1 : State.interp,
    m.initState.matchesState s0 →
    m.initState.matchesState s1 →
    p.agreeOnPubReg s0 s1 →
    ∀ (pubTr secTr1 secTr2 : Nat → In.interp) (t : Nat),
      t < K →
      p.maskPubOut (m.outAt s0 (fun k => p.mergeInputs (pubTr k) (secTr1 k)) t) =
        p.maskPubOut (m.outAt s1 (fun k => p.mergeInputs (pubTr k) (secTr2 k)) t)

/-- Unbounded sequential constant-time specification (`∀ t : Nat`) in merged-input form. -/
def QuartzSeqTraceNonInterference {In State Out : QType} (m : QSeqModule In State Out)
    (p : QSeqSecPartition In State Out) : Prop :=
  QuartzNonInterference m p.toQSecPartition ∧
    ∀ K : Nat, QuartzSeqTraceNonInterferenceK m p K

/-- Unbounded sequential constant-time specification relative to an inductive 2-copy state
invariant `Inv : Bits State.size → Bits State.size → Prop`. -/
def QuartzSeqTraceNonInterferenceWithInv {In State Out : QType} (m : QSeqModule In State Out)
    (p : QSeqSecPartition In State Out)
    (Inv : Bits State.size → Bits State.size → Prop) : Prop :=
  ∀ s0 s1 : State.interp,
    m.initState.matchesState s0 →
    m.initState.matchesState s1 →
    p.agreeOnPubReg s0 s1 →
    Inv (qtypeToBits State s0) (qtypeToBits State s1) →
    (∀ tr0 tr1 : Nat → In.interp,
      (∀ t, AgreeOn p.publicInMask (qtypeToBits In (tr0 t)) (qtypeToBits In (tr1 t))) →
      ∀ t : Nat,
        AgreeOn p.publicOutMask
          (qtypeToBits Out (m.outAt s0 tr0 t)) (qtypeToBits Out (m.outAt s1 tr1 t))) ∧
    (∀ (pubTr secTr1 secTr2 : Nat → In.interp) (t : Nat),
      (In.hasNoPadding = true) →
      p.maskPubOut (m.outAt s0 (fun k => p.mergeInputs (pubTr k) (secTr1 k)) t) =
        p.maskPubOut (m.outAt s1 (fun k => p.mergeInputs (pubTr k) (secTr2 k)) t))

/-- Combinational structural netlist constant-time specification (`evalNetlistOut`). -/
def NetlistCombNonInterference {In Out : QType} (nl : ElabNetlist)
    (p : QCombSecPartition In Out) (hIn : nl.piIds.size = In.size)
    (hOut : nl.poSigs.size = Out.size) : Prop :=
  (∀ (inp0 inp1 : Bits nl.piIds.size) (st0 st1 : Bits nl.flops.size),
    AgreeOn p.publicInMask (Bits.cast hIn inp0) (Bits.cast hIn inp1) →
    AgreeOn p.publicOutMask
      (Bits.cast hOut (evalNetlistOut nl inp0 st0))
      (Bits.cast hOut (evalNetlistOut nl inp1 st1))) ∧
  (∀ (pub sec1 sec2 : In.interp) (st1 st2 : Bits nl.flops.size),
    In.hasNoPadding = true →
    p.maskPubOut (qtypeOfBits Out (Bits.cast hOut
      (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec1))) st1))) =
    p.maskPubOut (qtypeOfBits Out (Bits.cast hOut
      (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec2))) st2))))

/-- Sequential gate-level `SeqCircuit` trace constant-time specification. -/
def NetlistSeqTraceNonInterference {In State Out : QType} (circ : SeqCircuit)
    (p : QSeqSecPartition In State Out) (m : QSeqModule In State Out)
    (hIn : circ.nIn = In.size) (hReg : circ.nReg = State.size)
    (hOut : circ.nOut = Out.size) : Prop :=
  (∀ (s0 s1 : State.interp) (tr0 tr1 : Nat → In.interp),
    m.initState.matchesState s0 →
    m.initState.matchesState s1 →
    p.agreeOnPubReg s0 s1 →
    (∀ t, AgreeOn p.publicInMask (qtypeToBits In (tr0 t)) (qtypeToBits In (tr1 t))) →
    ∀ t : Nat,
      AgreeOn p.publicOutMask
        (Bits.cast hOut (runTrace circ (Bits.cast hReg.symm (qtypeToBits State s0))
          (fun k => Bits.cast hIn.symm (qtypeToBits In (tr0 k))) t).2)
        (Bits.cast hOut (runTrace circ (Bits.cast hReg.symm (qtypeToBits State s1))
          (fun k => Bits.cast hIn.symm (qtypeToBits In (tr1 k))) t).2)) ∧
  (∀ (s0 s1 : State.interp) (pubTr secTr1 secTr2 : Nat → In.interp) (t : Nat),
    In.hasNoPadding = true →
    m.initState.matchesState s0 →
    m.initState.matchesState s1 →
    p.agreeOnPubReg s0 s1 →
    p.maskPubOut (qtypeOfBits Out (Bits.cast hOut (runTrace circ
      (Bits.cast hReg.symm (qtypeToBits State s0))
      (fun k => Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs (pubTr k) (secTr1 k)))) t).2)) =
    p.maskPubOut (qtypeOfBits Out (Bits.cast hOut (runTrace circ
      (Bits.cast hReg.symm (qtypeToBits State s1))
      (fun k => Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs (pubTr k) (secTr2 k)))) t).2)))

/-- Equip a gate-level `SeqCircuit` with `QSeqModule`'s reset admissibility discipline. -/
def withQuartzReset {In State Out : QType} (m : QSeqModule In State Out)
    (circ : SeqCircuit) (hReg : (flattenQSeq m).toSeqCircuit.nReg = circ.nReg) : SeqCircuit :=
  { circ with initOk := fun st => (flattenQSeq m).toSeqCircuit.initOk (Bits.cast hReg.symm st) }

/-! ## 3. AIG Realization, Counterexample Checker & `K`-Step Unrolling -/

/-- Lower a `QCombModule In Out` directly into `Cec.Seq.SeqAig` via
`compileWordToAigSeq` and `wordToSeqAig`. -/
abbrev qcombToSeqAig {In Out : QType} (q : QCombModule In Out) (hwf : q.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq q.flatten = some g)
    (p : QCombSecPartition In Out) :
    SeqAig q.flatten.toSeqCircuit (p.toSecPartition q) :=
  wordToSeqAig q.flatten (flattenQFns_checkWf q.body hwf) hc (p.toSecPartition q)
    (fun _ _ => trivial)

/-- Lower a `QSeqModule In State Out` directly into `Cec.Seq.SeqAig`. -/
abbrev qseqToSeqAig {In State Out : QType} (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq (flattenQSeq m) = some g)
    (p : QSeqSecPartition In State Out) :
    SeqAig (flattenQSeq m).toSeqCircuit (p.toQSecPartition.toSecPartition m) :=
  wordToSeqAig (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc (p.toQSecPartition.toSecPartition m)
    (fun _ _ => trivial)

/-- Atom environment decoder for an explicit 0-indexed list of atom values
(atom `n ≥ 1` maps to `vals.getD (n - 1) false`). -/
def cexEnvOfList (vals : List Bool) (n : Nat) : Bool :=
  if n == 0 then false else vals.getD (n - 1) false

/-- Decidable Boolean checker verifying whether `vals : List Bool` witnesses a genuine
`MiterCounterexample` on `cm : CecMiter`. -/
def checkMiterCexBool (cm : CecMiter) (vals : List Bool) : Bool :=
  let ρ := cexEnvOfList vals
  cm.outs.any fun p => cm.orig.evalLit ρ p.1 != cm.orig.evalLit ρ p.2

/-- Nested-pair `K`-element tuple type used for finite-horizon sequential unrolling. -/
def qvecType (t : QType) : Nat → QType
  | 0 => .unit
  | k + 1 => .pair t (qvecType t k)

/-- Build an input-trace tuple `(i 0, (i 1, ..., 0#0))` of type `(qvecType t K).interp`. -/
def qvecPack {t : QType} : {k : Nat} → (Nat → t.interp) → (qvecType t k).interp
  | 0, _ => 0#0
  | k + 1, f => (f 0, qvecPack (k := k) (fun idx => f (idx + 1)))

/-- Extract element `idx` from `(qvecType t k).interp`. -/
def qvecGet {t : QType} (d : t.interp) : {k : Nat} → (qvecType t k).interp → Nat → t.interp
  | 0, _, _ => d
  | _ + 1, (hd, _), 0 => hd
  | k + 1, (_, tl), idx + 1 => qvecGet d (k := k) tl idx

/-- Embed a multi-function `QFns` definition as a local `letFn` continuation so its
result can be invoked across `K` sequential steps. -/
def qfnsEmbedAsFn {var : QType → Type} {fn : QType → QType → Type} {a b c d : QType} :
    QFns var fn a b → (fn a b → QFns var fn c d) → QFns var fn c d
  | .retFn fnH argH body, cont => .letFn fnH argH body cont
  | .letFn fnH argH body rest, cont =>
      .letFn fnH argH body fun f => qfnsEmbedAsFn (rest f) cont

/-- Pure combinational `k`-cycle unrolled body invoking `stepFn` `k` times. -/
def qseqUnrollBody {var : QType → Type} {fn : QType → QType → Type} {In State Out : QType}
    (stepFn : fn (.pair State In) (.pair State Out)) :
    (k : Nat) → var (.pair State (qvecType In k)) → QEExpr var fn (qvecType Out k)
  | 0, _ => .ret .tt
  | k + 1, stIn =>
      let st : QExpr var fn State := .get (.pairL .hole (qvecType In (k + 1))) (.var stIn) .tt
      let ins : QExpr var fn (qvecType In (k + 1)) :=
        .get (.pairR State .hole) (.var stIn) .tt
      let in0 : QExpr var fn In := .get (.pairL .hole (qvecType In k)) ins .tt
      let inRest : QExpr var fn (qvecType In k) := .get (.pairR In .hole) ins .tt
      .bind "step" (.ret (.call stepFn (.binop .mkPair st in0))) fun res =>
        let st' : QExpr var fn State := .get (.pairL .hole Out) (.var res) .tt
        let out0 : QExpr var fn Out := .get (.pairR State .hole) (.var res) .tt
        .bind "tail" (.ret (.binop .mkPair st' inRest)) fun nextArg =>
          .bind "rest" (qseqUnrollBody stepFn k nextArg) fun outsRest =>
            .ret (.binop .mkPair out0 (.var outsRest))

/-- Combinational `K`-cycle BMC unrolling of a sequential Quartz module `m`. -/
def qseqUnrollComb {In State Out : QType} (m : QSeqModule In State Out) (K : Nat) :
    QCombModule (.pair State (qvecType In K)) (qvecType Out K) where
  name := "unroll"
  body := fun var fn => qfnsEmbedAsFn (m.step var fn) fun stepFn =>
    .retFn "unroll" "st_ins" (qseqUnrollBody stepFn K)

/-- Per-cycle bit mask replicated across `k` unrolled trace slots. -/
def qvecMask {t : QType} (m : Fin t.size → Bool) : (k : Nat) → Fin (qvecType t k).size → Bool
  | 0 => fun _ => false
  | k + 1 => pairBitMask m (qvecMask m k)

/-- Build the `QCombSecPartition` for the `K`-cycle unrolling `qseqUnrollComb m K`. -/
def qseqUnrollPartition {In State Out : QType}
    (p : QSeqSecPartition In State Out) (K : Nat) :
    QCombSecPartition (.pair State (qvecType In K)) (qvecType Out K) where
  publicInMask := pairBitMask p.pubRegMask (qvecMask p.publicInMask K)
  secretInMask := pairBitMask (fun r => !p.pubRegMask r) (qvecMask p.secretInMask K)
  publicOutMask := qvecMask p.publicOutMask K

end

/-! ## 4. Partition Bit-Mask & Packing Bridge Lemmas (`<= std3`) -/

public section

/-- Any canonical (`hasNoPadding = true`) `QType` satisfies exact roundtrip
`qtypeToBits (qtypeOfBits b) = b`. -/
theorem qtypeToBits_qtypeOfBits (t : QType) (hnp : t.hasNoPadding = true) (b : Bits t.size) :
    qtypeToBits t (qtypeOfBits t b) = b := by
  funext i
  dsimp only [qtypeToBits, qtypeOfBits]
  rw [QType.packedValid_of_hasNoPadding hnp (bitsToBitVec t.size b)]
  exact bitsToBitVec_getLsbD' b i

/-- Every pair of `QType`s satisfies `hasNoPadding` whenever both components do. -/
theorem qtype_pair_hasNoPadding {a b : QType}
    (ha : a.hasNoPadding = true) (hb : b.hasNoPadding = true) :
    (QType.pair a b).hasNoPadding = true := by
  dsimp only [QType.hasNoPadding]
  rw [ha, hb]
  rfl

theorem qvecType_hasNoPadding {t : QType} (ht : t.hasNoPadding = true) :
    ∀ k : Nat, (qvecType t k).hasNoPadding = true
  | 0 => rfl
  | k + 1 => qtype_pair_hasNoPadding ht (qvecType_hasNoPadding ht k)

theorem mergePubSecBits_agreeOn_pub {n : Nat} (pubMask secMask : Fin n → Bool)
    (pub sec1 sec2 : Bits n) :
    AgreeOn pubMask (mergePubSecBits pubMask secMask pub sec1)
      (mergePubSecBits pubMask secMask pub sec2) := by
  intro i hi
  simp [mergePubSecBits, hi]

theorem overrideSecretBits_agreeOn_compl {n : Nat} (pubMask secMask : Fin n → Bool)
    (hdisj : ∀ i : Fin n, ¬ (pubMask i = true ∧ secMask i = true))
    (base sec1 sec2 : Bits n) :
    AgreeOn pubMask (overrideSecretBits secMask base sec1)
      (overrideSecretBits secMask base sec2) := by
  intro i hi
  have hnot : secMask i = false := by
    cases hs : secMask i
    · rfl
    · exact absurd ⟨hi, hs⟩ (hdisj i)
  simp [overrideSecretBits, hnot]

theorem qcomb_mergeInputs_agreeOnPubIn {In Out : QType} (p : QCombSecPartition In Out)
    (hnp : In.hasNoPadding = true) (pub sec1 sec2 : In.interp) :
    p.agreeOnPubIn (p.mergeInputs pub sec1) (p.mergeInputs pub sec2) := by
  unfold QCombSecPartition.agreeOnPubIn QCombSecPartition.mergeInputs
  rw [qtypeToBits_qtypeOfBits In hnp, qtypeToBits_qtypeOfBits In hnp]
  exact mergePubSecBits_agreeOn_pub p.publicInMask p.secretInMask
    (qtypeToBits In pub) (qtypeToBits In sec1) (qtypeToBits In sec2)

theorem qcomb_maskPubOut_eq_of_agree {In Out : QType} (p : QCombSecPartition In Out)
    {y0 y1 : Out.interp} (h : p.agreeOnPubOut y0 y1) :
    p.maskPubOut y0 = p.maskPubOut y1 := by
  unfold QCombSecPartition.maskPubOut
  have hm : maskOut p.publicOutMask (qtypeToBits Out y0) =
      maskOut p.publicOutMask (qtypeToBits Out y1) :=
    (maskOut_eq_iff p.publicOutMask _ _).mpr h
  exact congrArg (qtypeOfBits Out) hm

theorem qcomb_agreeOnPubOut_of_maskPubOut_eq {In Out : QType} (p : QCombSecPartition In Out)
    (hnp : Out.hasNoPadding = true) {y0 y1 : Out.interp}
    (h : p.maskPubOut y0 = p.maskPubOut y1) :
    p.agreeOnPubOut y0 y1 := by
  have hm := congrArg (qtypeToBits Out) h
  unfold QCombSecPartition.maskPubOut at hm
  rw [qtypeToBits_qtypeOfBits Out hnp, qtypeToBits_qtypeOfBits Out hnp] at hm
  exact (maskOut_eq_iff p.publicOutMask _ _).mp hm

private theorem qtypeToBits_pair_eq (A B : QType) (x : (QType.pair A B).interp) (i : Nat)
    (hi : i < (QType.pair A B).size) :
    qtypeToBits (.pair A B) x ⟨i, hi⟩ =
      if h : i < B.size then qtypeToBits B x.2 ⟨i, h⟩
      else qtypeToBits A x.1 ⟨i - B.size, by simp only [QType.size] at hi; omega⟩ := by
  have hApp : ((QType.pair A B).pack x).getLsbD i = (A.pack x.1 ++ B.pack x.2).getLsbD i := rfl
  change ((QType.pair A B).pack x).getLsbD i = _
  rw [hApp, BitVec.getLsbD_append]
  split <;> rfl

theorem agreeOn_pair_iff {A B : QType} (mA : Fin A.size → Bool) (mB : Fin B.size → Bool)
    (x0 x1 : (QType.pair A B).interp) :
    AgreeOn (pairBitMask mA mB) (qtypeToBits (.pair A B) x0) (qtypeToBits (.pair A B) x1) ↔
      AgreeOn mA (qtypeToBits A x0.1) (qtypeToBits A x1.1) ∧
        AgreeOn mB (qtypeToBits B x0.2) (qtypeToBits B x1.2) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hIdx : B.size + i.val < (QType.pair A B).size := by
        simp only [QType.size]; omega
      have hge : ¬ (B.size + i.val < B.size) := by omega
      have hmask : pairBitMask mA mB ⟨B.size + i.val, hIdx⟩ = true := by
        dsimp only [pairBitMask]
        simp only [hge, ↓reduceDIte]
        have heq : (⟨B.size + i.val - B.size, by
          have := hIdx; simp only [QType.size] at this; omega⟩ : Fin A.size) = i :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact hi
      have hBit := h ⟨B.size + i.val, hIdx⟩ hmask
      rw [qtypeToBits_pair_eq, qtypeToBits_pair_eq] at hBit
      simp only [hge, ↓reduceDIte] at hBit
      have heq : (⟨B.size + i.val - B.size, by
        have := hIdx; simp only [QType.size] at this; omega⟩ : Fin A.size) = i :=
        Fin.ext (by dsimp; omega)
      simpa only [heq] using hBit
    · have hIdx : i.val < (QType.pair A B).size := by
        simp only [QType.size]; omega
      have hmask : pairBitMask mA mB ⟨i.val, hIdx⟩ = true := by
        dsimp only [pairBitMask]
        simp only [i.isLt, ↓reduceDIte]
        exact hi
      have hBit := h ⟨i.val, hIdx⟩ hmask
      rw [qtypeToBits_pair_eq, qtypeToBits_pair_eq] at hBit
      simp only [i.isLt, ↓reduceDIte] at hBit
      exact hBit
  · rintro ⟨hA, hB⟩ i hi
    rw [qtypeToBits_pair_eq, qtypeToBits_pair_eq]
    dsimp only [pairBitMask] at hi
    by_cases hlt : i.val < B.size
    · simp only [hlt, ↓reduceDIte] at hi ⊢
      exact hB ⟨i.val, hlt⟩ hi
    · simp only [hlt, ↓reduceDIte] at hi ⊢
      exact hA ⟨i.val - B.size, by have := i.isLt; simp only [QType.size] at this; omega⟩ hi

theorem qcombAgree_implies_ct {In Out : QType} (q : QCombModule In Out)
    (p : QCombSecPartition In Out) (hnp : In.hasNoPadding = true)
    (h : QuartzCombAgreeNonInterference q p) :
    QuartzCombNonInterference q p := by
  intro pub sec1 sec2
  exact qcomb_maskPubOut_eq_of_agree p (h _ _ (qcomb_mergeInputs_agreeOnPubIn p hnp pub sec1 sec2))

theorem pubSecPair_ct_of_agree {PubIn SecIn Out : QType}
    (q : QCombModule (.pair PubIn SecIn) Out)
    (publicOutMask : Fin Out.size → Bool)
    (h : QuartzCombAgreeNonInterference q
      (QCombSecPartition.pubSecPair PubIn SecIn Out publicOutMask))
    (pub : PubIn.interp) (sec1 sec2 : SecIn.interp) :
    (QCombSecPartition.pubSecPair PubIn SecIn Out publicOutMask).maskPubOut (q.eval (pub, sec1)) =
      (QCombSecPartition.pubSecPair PubIn SecIn Out publicOutMask).maskPubOut
        (q.eval (pub, sec2)) := by
  apply qcomb_maskPubOut_eq_of_agree
  apply h
  unfold QCombSecPartition.agreeOnPubIn QCombSecPartition.pubSecPair QCombSecPartition.ofMasks
  rw [agreeOn_pair_iff]
  exact ⟨AgreeOn.refl _ _, fun _ hfalse => by cases hfalse⟩

/-! ## 5. Combinational Quartz Self-Composition Noninterference (`<= std3`) -/

private theorem unpackBits_single_qtypeToBits (t : QType) (x : t.interp) {m : Nat}
    (h1 : t.size = m) (h2 : m = [t.size].sum) :
    unpackBits (ws := [t.size]) (Bits.cast h2 (Bits.cast h1 (qtypeToBits t x))) =
      (t.pack x, ()) := by
  refine Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => ?_) rfl
  dsimp only [unpackBits, Bits.cast, qtypeToBits]
  rw [bitsToBitVec_getLsbD' _ ⟨k, hk⟩]
  rfl

private theorem qcomb_flatten_toSeqCircuit_out_bits {In Out : QType} (q : QCombModule In Out)
    (hwf : q.Wf) (x : In.interp) (st : Bits q.flatten.toSeqCircuit.nReg) :
    Bits.cast (by simp [WordModule.toSeqCircuit])
      (q.flatten.toSeqCircuit.outFn
        (Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In x)) st) =
      qtypeToBits Out (q.eval x) := by
  have hInPack : unpackBits (ws := [In.size])
      (Bits.cast (Nat.add_zero In.size).symm (qtypeToBits In x)) = (In.pack x, ()) :=
    unpackBits_single_qtypeToBits In x (Nat.add_zero In.size).symm rfl
  have hStZero : unpackBits (ws := []) st = () := rfl
  have hFl := qcomb_flatten_sound q hwf x
  have hOutPack : q.flatten.toSeqCircuit.outFn
      (Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In x)) st =
      Bits.cast (by simp [WordModule.toSeqCircuit])
        (packBits (ws := [Out.size]) (Out.pack (q.eval x), ())) := by
    dsimp only [WordModule.toSeqCircuit, QCombModule.flatten] at hFl ⊢
    rw [hInPack, hStZero]
    dsimp only [WordModule.evalComb] at hFl
    rw [hFl]
    rfl
  rw [hOutPack]
  funext j
  simp [Bits.cast, packBits, qtypeToBits]
  rfl

private theorem qcomb_flatten_toSeqCircuit_agree_out {In Out : QType} (q : QCombModule In Out)
    (hwf : q.Wf) (p : QCombSecPartition In Out) (x0 x1 : In.interp)
    (st0 st1 : Bits q.flatten.toSeqCircuit.nReg)
    (h : AgreeOn (p.toSecPartition q).obsPO
      (q.flatten.toSeqCircuit.outFn
        (Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In x0)) st0)
      (q.flatten.toSeqCircuit.outFn
        (Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In x1)) st1)) :
    p.agreeOnPubOut (q.eval x0) (q.eval x1) := by
  have h0 := qcomb_flatten_toSeqCircuit_out_bits q hwf x0 st0
  have h1 := qcomb_flatten_toSeqCircuit_out_bits q hwf x1 st1
  intro j hj
  have hb := h ⟨j.val, by simp [WordModule.toSeqCircuit]⟩ hj
  rw [← h0, ← h1]
  exact hb

/-- Extract `QuartzCombAgreeNonInterference` directly from `TraceNonInterference` on the
combinational flattened `SeqCircuit`. -/
theorem qcomb_agreeNI_of_traceNI {In Out : QType} (q : QCombModule In Out) (hwf : q.Wf)
    (p : QCombSecPartition In Out)
    (hNI : TraceNonInterference q.flatten.toSeqCircuit (p.toSecPartition q)) :
    QuartzCombAgreeNonInterference q p := by
  intro x0 x1 hIn
  let s0 : Bits q.flatten.toSeqCircuit.nReg := Bits.zero _
  let tr0 : Nat → Bits q.flatten.toSeqCircuit.nIn :=
    fun _ => Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In x0)
  let tr1 : Nat → Bits q.flatten.toSeqCircuit.nIn :=
    fun _ => Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In x1)
  have hInit : q.flatten.toSeqCircuit.initOk s0 := by
    dsimp [WordModule.toSeqCircuit, QCombModule.flatten, WordModule.initOk, flattenQFns]
    intro i; exact absurd i.isLt (by simp)
  have hReg : AgreeOn (p.toSecPartition q).pubReg s0 s0 := AgreeOn.refl _ _
  have hPI : ∀ t, AgreeOn (p.toSecPartition q).pubPI (tr0 t) (tr1 t) := by
    intro _ i hi
    exact hIn ⟨i.val, by have := i.isLt; simp [WordModule.toSeqCircuit] at this; omega⟩ hi
  have hAss0 : ∀ t, q.flatten.toSeqCircuit.assume (tr0 t)
      (stateAt q.flatten.toSeqCircuit s0 tr0 t) :=
    fun _ c hc => by cases hc
  have hAss1 : ∀ t, q.flatten.toSeqCircuit.assume (tr1 t)
      (stateAt q.flatten.toSeqCircuit s0 tr1 t) :=
    fun _ c hc => by cases hc
  have hOut := hNI s0 s0 hInit hInit hReg trivial tr0 tr1 hPI hAss0 hAss1
    (fun _ => trivial) (fun _ => trivial) 0
  exact qcomb_flatten_toSeqCircuit_agree_out q hwf p x0 x1 s0 s0 hOut

/-- End-to-end `<= std3` combinational self-composition theorem: `MiterEquiv` on
`selfCompMiter (qcombToSeqAig q hwf hc p)` establishes `QuartzCombAgreeNonInterference` and
(for canonical `In.hasNoPadding = true`) `QuartzCombNonInterference`:
`∀ pub sec1 sec2, p.maskPubOut (q.eval (p.mergeInputs pub sec1)) = ...`. -/
theorem qcomb_ct_of_selfCompMiter {In Out : QType} (q : QCombModule In Out) (hwf : q.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq q.flatten = some g)
    (p : QCombSecPartition In Out)
    (hBound : 2 * scNodeBound (qcombToSeqAig q hwf hc p) < 4294967296)
    (hm : MiterEquiv (selfCompMiter (qcombToSeqAig q hwf hc p))) :
    TraceNonInterference q.flatten.toSeqCircuit (p.toSecPartition q) ∧
      QuartzCombAgreeNonInterference q p ∧
      (In.hasNoPadding = true → QuartzCombNonInterference q p) := by
  have hNI : TraceNonInterference q.flatten.toSeqCircuit (p.toSecPartition q) :=
    selfCompMiter_implies_traceNonInterference (qcombToSeqAig q hwf hc p) hBound hm
  have hAgree : QuartzCombAgreeNonInterference q p := qcomb_agreeNI_of_traceNI q hwf p hNI
  exact ⟨hNI, hAgree, fun hnp => qcombAgree_implies_ct q p hnp hAgree⟩

/-- End-to-end `<= std3` combinational FRAIG self-composition theorem: closing the lowered
`selfCompMiter` with `Cec.verifyCecFraig` establishes `QuartzCombAgreeNonInterference` and
`QuartzCombNonInterference`. -/
theorem qcomb_ct_of_fraig {In Out : QType} (q : QCombModule In Out) (hwf : q.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq q.flatten = some g)
    (p : QCombSecPartition In Out)
    (hBound : 2 * scNodeBound (qcombToSeqAig q hwf hc p) < 4294967296)
    (hpWf : checkCecProbWf (cecProbOfMiter (selfCompMiter (qcombToSeqAig q hwf hc p))) = true)
    (fuel : Nat) (steps : List Cec.FraigStep)
    (hver : Cec.verifyCecFraig fuel
      (cecProbOfMiter (selfCompMiter (qcombToSeqAig q hwf hc p))) steps = true) :
    TraceNonInterference q.flatten.toSeqCircuit (p.toSecPartition q) ∧
      QuartzCombAgreeNonInterference q p ∧
      (In.hasNoPadding = true → QuartzCombNonInterference q p) := by
  have hNI : TraceNonInterference q.flatten.toSeqCircuit (p.toSecPartition q) :=
    wordSeq_nonInterference_of_fraig q.flatten (flattenQFns_checkWf q.body hwf) hc
      (p.toSecPartition q) (fun _ _ => trivial) hBound hpWf fuel steps hver
  have hAgree : QuartzCombAgreeNonInterference q p := qcomb_agreeNI_of_traceNI q hwf p hNI
  exact ⟨hNI, hAgree, fun hnp => qcombAgree_implies_ct q p hnp hAgree⟩

/-! ## 6. Sequential Quartz Self-Composition Noninterference (`<= std3`) -/

/-- Lift `QuartzNonInterference m p.toQSecPartition` directly to `QuartzSeqTraceNonInterference`. -/
theorem quartzNonInterference_implies_seqTraceNI {In State Out : QType}
    (m : QSeqModule In State Out) (p : QSeqSecPartition In State Out)
    (hnp : In.hasNoPadding = true)
    (hNI : QuartzNonInterference m p.toQSecPartition) :
    QuartzSeqTraceNonInterference m p := by
  refine ⟨hNI, fun K s0 s1 hs0 hs1 hReg pubTr secTr1 secTr2 t _ => ?_⟩
  apply qcomb_maskPubOut_eq_of_agree p.toCombPartition
  apply hNI s0 s1 hs0 hs1 hReg
  intro k
  exact qcomb_mergeInputs_agreeOnPubIn p.toCombPartition hnp (pubTr k) (secTr1 k) (secTr2 k)

/-- Unbounded and `k`-step sequential CT from `verifyCecFraig` on
`selfCompMiter (qseqToSeqAig ...)` (`<= std3`): wraps `quartzSeq_nonInterference` and also yields
typed merged-input trace equivalence for every horizon `K : Nat`. -/
theorem qseq_ct_of_fraig {In State Out : QType} (m : QSeqModule In State Out) (hwf : m.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq (flattenQSeq m) = some g)
    (p : QSeqSecPartition In State Out)
    (hBound : 2 * scNodeBound (qseqToSeqAig m hwf hc p) < 4294967296)
    (hpWf : checkCecProbWf (cecProbOfMiter (selfCompMiter (qseqToSeqAig m hwf hc p))) = true)
    (fuel : Nat) (steps : List Cec.FraigStep)
    (hver : Cec.verifyCecFraig fuel
      (cecProbOfMiter (selfCompMiter (qseqToSeqAig m hwf hc p))) steps = true) :
    TraceNonInterference (flattenQSeq m).toSeqCircuit (p.toQSecPartition.toSecPartition m) ∧
      QuartzNonInterference m p.toQSecPartition ∧
      (In.hasNoPadding = true → QuartzSeqTraceNonInterference m p) := by
  have hQ := quartzSeq_nonInterference m hwf hc p.toQSecPartition hBound hpWf fuel steps hver
  exact ⟨hQ.1, hQ.2, fun hnp => quartzNonInterference_implies_seqTraceNI m p hnp hQ.2⟩

private theorem flattenQSeq_toSeqCircuit_initOk {In State Out : QType}
    (m : QSeqModule In State Out) (s0 : State.interp)
    (hm : m.initState.matchesState s0) :
    (flattenQSeq m).toSeqCircuit.initOk
      (Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits State s0)) := by
  have hInit := flattenQSeq_initOk_of_matchesState m s0 hm
  dsimp only [WordModule.toSeqCircuit, WordModule.initOk] at hInit ⊢
  intro i
  have hiLt : i.val < State.size := Nat.lt_of_lt_of_eq i.isLt (Nat.add_zero State.size)
  have hEqPack : (packBits (ws := [State.size]) (State.pack s0, ())) ⟨i.val, hiLt⟩ =
      (Bits.cast (Nat.add_zero State.size).symm (qtypeToBits State s0)) i := by
    simp [Bits.cast, packBits, qtypeToBits, hiLt]
    rfl
  have hi := hInit ⟨i.val, hiLt⟩
  change match (flattenQSeq m).latchReset.getD i.val LatchReset.undef with
    | LatchReset.zero =>
        Bits.cast (Nat.add_zero State.size).symm (qtypeToBits State s0) i = false
    | LatchReset.one =>
        Bits.cast (Nat.add_zero State.size).symm (qtypeToBits State s0) i = true
    | LatchReset.undef => True
  rw [← hEqPack]
  exact hi

private theorem flattenQSeq_toSeqCircuit_stateAt {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (s0 : State.interp) (tr : Nat → In.interp) :
    ∀ k : Nat,
      stateAt (flattenQSeq m).toSeqCircuit
          (Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits State s0))
          (fun t => Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In (tr t))) k =
        Bits.cast (by simp [WordModule.toSeqCircuit])
          (qtypeToBits State (m.stateAt s0 tr k))
  | 0 => rfl
  | k + 1 => by
      rw [stateAt_succ, flattenQSeq_toSeqCircuit_stateAt m hwf s0 tr k]
      have hInUnp : unpackBits (ws := [In.size])
          (Bits.cast (Nat.add_zero In.size).symm (qtypeToBits In (tr k))) =
          (In.pack (tr k), ()) :=
        unpackBits_single_qtypeToBits In (tr k) (Nat.add_zero In.size).symm rfl
      have hStUnp : unpackBits (ws := [State.size])
          (Bits.cast (Nat.add_zero State.size).symm
            (qtypeToBits State (m.stateAt s0 tr k))) =
          (State.pack (m.stateAt s0 tr k), ()) :=
        unpackBits_single_qtypeToBits State (m.stateAt s0 tr k)
          (Nat.add_zero State.size).symm rfl
      have hFl := flattenQSeq_sound m hwf (m.stateAt s0 tr k) (tr k)
      dsimp only [QSeqModule.stateAt]
      funext i
      dsimp only [WordModule.toSeqCircuit]
      rw [hInUnp, hStUnp]
      have hFst := congrArg Prod.fst hFl
      dsimp only at hFst
      rw [hFst]
      have hi : i.val < State.size := Nat.lt_of_lt_of_eq i.isLt (Nat.add_zero State.size)
      simp [Bits.cast, packBits, qtypeToBits, QSeqModule.stepFn, hi]
      rfl

private theorem flattenQSeq_toSeqCircuit_runTrace_out {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (s0 : State.interp) (tr : Nat → In.interp) (k : Nat) :
    (runTrace (flattenQSeq m).toSeqCircuit
        (Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits State s0))
        (fun t => Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In (tr t))) k).2 =
      Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits Out (m.outAt s0 tr k)) := by
  rw [runTrace_snd, flattenQSeq_toSeqCircuit_stateAt m hwf s0 tr k]
  have hInUnp : unpackBits (ws := [In.size])
      (Bits.cast (Nat.add_zero In.size).symm (qtypeToBits In (tr k))) =
      (In.pack (tr k), ()) :=
    unpackBits_single_qtypeToBits In (tr k) (Nat.add_zero In.size).symm rfl
  have hStUnp : unpackBits (ws := [State.size])
      (Bits.cast (Nat.add_zero State.size).symm
        (qtypeToBits State (m.stateAt s0 tr k))) =
      (State.pack (m.stateAt s0 tr k), ()) :=
    unpackBits_single_qtypeToBits State (m.stateAt s0 tr k)
      (Nat.add_zero State.size).symm rfl
  have hFl := flattenQSeq_sound m hwf (m.stateAt s0 tr k) (tr k)
  unfold QSeqModule.outAt
  funext j
  dsimp only [WordModule.toSeqCircuit]
  rw [hInUnp, hStUnp]
  have hSnd := congrArg Prod.snd hFl
  dsimp only at hSnd
  rw [hSnd]
  have hj : j.val < Out.size := Nat.lt_of_lt_of_eq j.isLt (Nat.add_zero Out.size)
  simp [Bits.cast, packBits, qtypeToBits, QSeqModule.stepFn, hj]
  rfl

/-- Lift `TraceNonInterferenceWithInv` on `(flattenQSeq m).toSeqCircuit` to typed Quartz
trace noninterference `QuartzSeqTraceNonInterferenceWithInv m p Inv`. -/
theorem traceNIWithInv_implies_quartzSeqWithInv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf) (p : QSeqSecPartition In State Out)
    (Inv : Bits State.size → Bits State.size → Prop)
    (hNI : TraceNonInterferenceWithInv (flattenQSeq m).toSeqCircuit
      (p.toQSecPartition.toSecPartition m) Inv) :
    QuartzSeqTraceNonInterferenceWithInv m p Inv := by
  intro s0 s1 hs0 hs1 hReg hInv
  have hTrace : ∀ (tr0 tr1 : Nat → In.interp),
      (∀ t, AgreeOn p.publicInMask (qtypeToBits In (tr0 t)) (qtypeToBits In (tr1 t))) →
      ∀ t : Nat,
        AgreeOn p.publicOutMask (qtypeToBits Out (m.outAt s0 tr0 t))
          (qtypeToBits Out (m.outAt s1 tr1 t)) := by
    intro tr0 tr1 hPI t
    let s0C : Bits (flattenQSeq m).toSeqCircuit.nReg :=
      Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits State s0)
    let s1C : Bits (flattenQSeq m).toSeqCircuit.nReg :=
      Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits State s1)
    have hInit0 : (flattenQSeq m).toSeqCircuit.initOk s0C :=
      flattenQSeq_toSeqCircuit_initOk m s0 hs0
    have hInit1 : (flattenQSeq m).toSeqCircuit.initOk s1C :=
      flattenQSeq_toSeqCircuit_initOk m s1 hs1
    have hRegC : AgreeOn (p.toQSecPartition.toSecPartition m).pubReg s0C s1C := by
      intro r hr
      exact hReg ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (by simp [WordModule.toSeqCircuit])⟩ hr
    let tr0C : Nat → Bits (flattenQSeq m).toSeqCircuit.nIn :=
      fun k => Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In (tr0 k))
    let tr1C : Nat → Bits (flattenQSeq m).toSeqCircuit.nIn :=
      fun k => Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In (tr1 k))
    have hPIC : ∀ k, AgreeOn (p.toQSecPartition.toSecPartition m).pubPI (tr0C k) (tr1C k) := by
      intro k i hi
      exact hPI k ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (by simp [WordModule.toSeqCircuit])⟩ hi
    have hAss0 : ∀ k, (flattenQSeq m).toSeqCircuit.assume (tr0C k)
        (stateAt (flattenQSeq m).toSeqCircuit s0C tr0C k) := fun _ c hc => by cases hc
    have hAss1 : ∀ k, (flattenQSeq m).toSeqCircuit.assume (tr1C k)
        (stateAt (flattenQSeq m).toSeqCircuit s1C tr1C k) := fun _ c hc => by cases hc
    have hOut := hNI s0C s1C hInit0 hInit1 hRegC hInv tr0C tr1C hPIC hAss0 hAss1
      (fun _ => trivial) (fun _ => trivial) t
    have hRun0 := flattenQSeq_toSeqCircuit_runTrace_out m hwf s0 tr0 t
    have hRun1 := flattenQSeq_toSeqCircuit_runTrace_out m hwf s1 tr1 t
    intro j hj
    have hjC : j.val < (flattenQSeq m).toSeqCircuit.nOut :=
      Nat.lt_of_lt_of_eq j.isLt (by simp [WordModule.toSeqCircuit])
    have h0 := hOut ⟨j.val, hjC⟩ hj
    have hR0 := congrFun hRun0 ⟨j.val, hjC⟩
    have hR1 := congrFun hRun1 ⟨j.val, hjC⟩
    exact (hR0.symm.trans (h0.trans hR1))
  refine ⟨hTrace, fun pubTr secTr1 secTr2 t hnp => ?_⟩
  apply qcomb_maskPubOut_eq_of_agree p.toCombPartition
  apply hTrace
  intro k
  exact qcomb_mergeInputs_agreeOnPubIn p.toCombPartition hnp (pubTr k) (secTr1 k) (secTr2 k)

/-- Inductive sequential self-composition bridge with a 2-copy `InvAig` relational state
invariant (`selfCompMiterWithInv`, `<= std3`): `MiterEquiv` proves both
`TraceNonInterferenceWithInv` and typed `QuartzSeqTraceNonInterferenceWithInv`. -/
theorem qseq_ct_with_inv_of_miterEquiv {In State Out : QType} (m : QSeqModule In State Out)
    (hwf : m.Wf) {g : AigerSeq} (hc : compileWordToAigSeq (flattenQSeq m) = some g)
    (p : QSeqSecPartition In State Out)
    {Inv : Bits (flattenQSeq m).toSeqCircuit.nReg →
           Bits (flattenQSeq m).toSeqCircuit.nReg → Prop}
    (inv : InvAig (flattenQSeq m).toSeqCircuit Inv)
    (hBound : 2 * scNodeBound (qseqToSeqAig m hwf hc p) inv.aig.nodes.size < 4294967296)
    (hm : MiterEquiv (selfCompMiterWithInv (qseqToSeqAig m hwf hc p) inv)) :
    TraceNonInterferenceWithInv (flattenQSeq m).toSeqCircuit
        (p.toQSecPartition.toSecPartition m) Inv ∧
      QuartzSeqTraceNonInterferenceWithInv m p Inv := by
  have hNI : TraceNonInterferenceWithInv (flattenQSeq m).toSeqCircuit
      (p.toQSecPartition.toSecPartition m) Inv :=
    quartzSeq_nonInterference_with_inv m hwf hc (p.toQSecPartition.toSecPartition m)
      (fun _ _ => trivial) inv hBound hm
  exact ⟨hNI, traceNIWithInv_implies_quartzSeqWithInv m hwf p Inv hNI⟩

/-! ### 6b. Finite `K`-Step Sequential Unrolling (`qseqUnrollComb`) Correctness (`<= std3`) -/

private theorem qfnsEmbedAsFn_rel {a b c d : QType} {var1 var2 : QType → Type}
    {fn1 fn2 : QType → QType → Type} {Γf : QFnCtx fn1 fn2}
    {f1 : QFns var1 fn1 a b} {f2 : QFns var2 fn2 a b}
    (cont1 : fn1 a b → QFns var1 fn1 c d) (cont2 : fn2 a b → QFns var2 fn2 c d)
    (hcont : ∀ Γf' g1 g2,
      (⟨(a, b), (g1, g2)⟩ : Σ sig : QType × QType, fn1 sig.1 sig.2 × fn2 sig.1 sig.2) ∈ Γf' →
      QFnsRel Γf' (cont1 g1) (cont2 g2))
    (hr : QFnsRel Γf f1 f2) :
    QFnsRel Γf (qfnsEmbedAsFn f1 cont1) (qfnsEmbedAsFn f2 cont2) := by
  induction hr with
  | letFn fnH argH hb hk ih =>
      exact QFnsRel.letFn fnH argH hb fun g1 g2 => ih g1 g2 cont1 cont2 hcont
  | retFn fnH argH hb =>
      exact QFnsRel.letFn fnH argH hb fun g1 g2 => hcont _ g1 g2 List.mem_cons_self

private theorem qfnsEmbedAsFn_wf {a b c d : QType}
    (f : (var : QType → Type) → (fn : QType → QType → Type) → QFns var fn a b)
    (hf : QFns.Wf f)
    (cont : ∀ {var fn}, fn a b → QFns var fn c d)
    (hcont : ∀ var1 var2 fn1 fn2 Γf f1 f2,
      (⟨(a, b), (f1, f2)⟩ : Σ sig : QType × QType, fn1 sig.1 sig.2 × fn2 sig.1 sig.2) ∈ Γf →
      QFnsRel Γf (cont (var := var1) (fn := fn1) f1) (cont (var := var2) (fn := fn2) f2)) :
    QFns.Wf (fun var fn => qfnsEmbedAsFn (f var fn) (cont (var := var) (fn := fn))) :=
  fun var1 var2 fn1 fn2 =>
    qfnsEmbedAsFn_rel (cont (var := var1) (fn := fn1)) (cont (var := var2) (fn := fn2))
      (hcont var1 var2 fn1 fn2) (hf var1 var2 fn1 fn2)

private theorem qseqUnrollBody_rel {In State Out : QType}
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    (k : Nat) (Γv : QVarCtx var1 var2) (Γf : QFnCtx fn1 fn2)
    {sFn1 : fn1 (.pair State In) (.pair State Out)}
    {sFn2 : fn2 (.pair State In) (.pair State Out)}
    (hsFn : (⟨(.pair State In, .pair State Out), (sFn1, sFn2)⟩ :
      Σ sig : QType × QType, fn1 sig.1 sig.2 × fn2 sig.1 sig.2) ∈ Γf)
    {v1 : var1 (.pair State (qvecType In k))} {v2 : var2 (.pair State (qvecType In k))}
    (hv : (⟨.pair State (qvecType In k), (v1, v2)⟩ :
      Σ t, var1 t × var2 t) ∈ Γv) :
    QEExprRel Γv Γf (qseqUnrollBody sFn1 k v1) (qseqUnrollBody sFn2 k v2) := by
  induction k generalizing Γv with
  | zero =>
      exact QEExprRel.ret (QExprRel.const _)
  | succ k ih =>
      unfold qseqUnrollBody
      have hVar : QExprRel Γv Γf (QExpr.var v1) (QExpr.var v2) := QExprRel.var hv
      have hSt : QExprRel Γv Γf
          (QExpr.get (.pairL .hole (qvecType In (k + 1))) (.var v1) .tt)
          (QExpr.get (.pairL .hole (qvecType In (k + 1))) (.var v2) .tt) :=
        QExprRel.get (.pairL .hole (qvecType In (k + 1))) hVar (QExprRel.const (t := .unit) 0#0)
      have hIns : QExprRel Γv Γf
          (QExpr.get (.pairR State .hole) (.var v1) .tt)
          (QExpr.get (.pairR State .hole) (.var v2) .tt) :=
        QExprRel.get (.pairR State .hole) hVar (QExprRel.const (t := .unit) 0#0)
      have hIn0 : QExprRel Γv Γf
          (QExpr.get (.pairL .hole (qvecType In k))
            (.get (.pairR State .hole) (.var v1) .tt) .tt)
          (QExpr.get (.pairL .hole (qvecType In k))
            (.get (.pairR State .hole) (.var v2) .tt) .tt) :=
        QExprRel.get (.pairL .hole (qvecType In k)) hIns (QExprRel.const (t := .unit) 0#0)
      have hRest : QExprRel Γv Γf
          (QExpr.get (.pairR In .hole) (.get (.pairR State .hole) (.var v1) .tt) .tt)
          (QExpr.get (.pairR In .hole) (.get (.pairR State .hole) (.var v2) .tt) .tt) :=
        QExprRel.get (.pairR In .hole) hIns (QExprRel.const (t := .unit) 0#0)
      refine QEExprRel.bind "step"
        (QEExprRel.ret (QExprRel.call hsFn (QExprRel.binop .mkPair hSt hIn0))) fun r1 r2 => ?_
      have hRVar : QExprRel (⟨.pair State Out, (r1, r2)⟩ :: Γv) Γf
          (QExpr.var r1) (QExpr.var r2) := QExprRel.var List.mem_cons_self
      have hSt' : QExprRel (⟨.pair State Out, (r1, r2)⟩ :: Γv) Γf
          (QExpr.get (.pairL .hole Out) (.var r1) .tt)
          (QExpr.get (.pairL .hole Out) (.var r2) .tt) :=
        QExprRel.get (.pairL .hole Out) hRVar (QExprRel.const (t := .unit) 0#0)
      have hRestM := QExprRel.mono (Γv' := ⟨.pair State Out, (r1, r2)⟩ :: Γv) (Γf' := Γf)
        (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hf => hf) hRest
      refine QEExprRel.bind "tail"
        (QEExprRel.ret (QExprRel.binop .mkPair hSt' hRestM)) fun n1 n2 => ?_
      have hSub := ih (⟨.pair State (qvecType In k), (n1, n2)⟩ ::
        ⟨.pair State Out, (r1, r2)⟩ :: Γv) List.mem_cons_self
      refine QEExprRel.bind "rest" hSub fun o1 o2 => ?_
      have hOut0M : QExprRel (⟨qvecType Out k, (o1, o2)⟩ ::
          ⟨.pair State (qvecType In k), (n1, n2)⟩ ::
          ⟨.pair State Out, (r1, r2)⟩ :: Γv) Γf (QExpr.var r1) (QExpr.var r2) :=
        QExprRel.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hOut0R : QExprRel (⟨qvecType Out k, (o1, o2)⟩ ::
          ⟨.pair State (qvecType In k), (n1, n2)⟩ ::
          ⟨.pair State Out, (r1, r2)⟩ :: Γv) Γf
          (QExpr.get (.pairR State .hole) (.var r1) .tt)
          (QExpr.get (.pairR State .hole) (.var r2) .tt) :=
        QExprRel.get (.pairR State .hole) hOut0M (QExprRel.const (t := .unit) 0#0)
      exact QEExprRel.ret (QExprRel.binop .mkPair hOut0R (QExprRel.var List.mem_cons_self))

theorem qseqUnrollComb_wf {In State Out : QType} (m : QSeqModule In State Out)
    (hwf : m.Wf) (K : Nat) :
    (qseqUnrollComb m K).Wf := by
  refine qfnsEmbedAsFn_wf m.step hwf.1
    (fun sFn => .retFn "unroll" "st_ins" (qseqUnrollBody sFn K)) ?_
  intro var1 var2 fn1 fn2 Γf f1 f2 hf
  exact QFnsRel.retFn "unroll" "st_ins" fun x1 x2 =>
    qseqUnrollBody_rel K [⟨.pair State (qvecType In K), (x1, x2)⟩] Γf hf List.mem_cons_self

private theorem qfnsEmbedAsFn_interp {a b c d : QType}
    (fs : QFns QType.interp QType.interpFn a b)
    (cont : QType.interpFn a b → QFns QType.interp QType.interpFn c d)
    (x : c.interp) :
    (qfnsEmbedAsFn fs cont).interp x = (cont fs.interp).interp x := by
  induction fs with
  | retFn _ _ body => rfl
  | letFn _ _ body rest ih =>
      dsimp only [qfnsEmbedAsFn, QFns.interp]
      exact ih _

private theorem qseq_stateAt_shift {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (tr : Nat → In.interp) :
    ∀ idx : Nat,
      m.stateAt s0 tr (idx + 1) =
        m.stateAt (m.stepFn s0 (tr 0)).1 (fun j => tr (j + 1)) idx
  | 0 => rfl
  | idx + 1 => by
      change (m.stepFn (m.stateAt s0 tr (idx + 1)) (tr (idx + 1))).1 =
        (m.stepFn (m.stateAt (m.stepFn s0 (tr 0)).1 (fun j => tr (j + 1)) idx)
          (tr (idx + 1))).1
      rw [qseq_stateAt_shift m s0 tr idx]

private theorem qseq_outAt_shift {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (tr : Nat → In.interp) (idx : Nat) :
    m.outAt s0 tr (idx + 1) =
      m.outAt (m.stepFn s0 (tr 0)).1 (fun j => tr (j + 1)) idx := by
  unfold QSeqModule.outAt
  rw [qseq_stateAt_shift m s0 tr idx]

private theorem qvecPack_congr {t : QType} {f g : Nat → t.interp} :
    ∀ k : Nat, (∀ i, i < k → f i = g i) → qvecPack (k := k) f = qvecPack (k := k) g
  | 0, _ => rfl
  | k + 1, h => Prod.ext (h 0 (Nat.zero_lt_succ k))
      (qvecPack_congr k fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

private theorem qseqUnrollBody_eval {In State Out : QType}
    (m : QSeqModule In State Out) (k : Nat) (s0 : State.interp) (tr : Nat → In.interp) :
    (qseqUnrollBody (fun p : State.interp × In.interp => m.stepFn p.1 p.2) k
        (s0, qvecPack tr)).interp =
      qvecPack (k := k) (m.outAt s0 tr) := by
  induction k generalizing s0 tr with
  | zero => rfl
  | succ k ih =>
      dsimp only [qseqUnrollBody, QEExpr.interp, QExpr.interp, QBinop.interp,
        QPath.get, qvecPack, QSeqModule.outAt, QSeqModule.stepFn]
      have hRec := ih (m.stepFn s0 (tr 0)).1 (fun idx => tr (idx + 1))
      dsimp only [QSeqModule.stepFn] at hRec
      rw [hRec]
      exact Prod.ext rfl (qvecPack_congr k fun idx _ => by
        exact (qseq_outAt_shift m s0 tr idx).symm)

theorem qseqUnrollComb_eval {In State Out : QType} (m : QSeqModule In State Out)
    (K : Nat) (s0 : State.interp) (tr : Nat → In.interp) :
    (qseqUnrollComb m K).eval (s0, qvecPack tr) =
      qvecPack (k := K) (m.outAt s0 tr) := by
  dsimp only [QCombModule.eval, qseqUnrollComb]
  rw [qfnsEmbedAsFn_interp]
  dsimp only [QFns.interp]
  exact qseqUnrollBody_eval m K s0 tr

private theorem qvecPack_agree {t : QType} (m : Fin t.size → Bool) (tr0 tr1 : Nat → t.interp)
    (k : Nat) (h : ∀ idx, idx < k → AgreeOn m (qtypeToBits t (tr0 idx)) (qtypeToBits t (tr1 idx))) :
    AgreeOn (qvecMask m k) (qtypeToBits (qvecType t k) (qvecPack (k := k) tr0))
      (qtypeToBits (qvecType t k) (qvecPack (k := k) tr1)) := by
  induction k generalizing tr0 tr1 with
  | zero => intro _ hfalse; cases hfalse
  | succ k ih =>
      change AgreeOn (pairBitMask m (qvecMask m k))
        (qtypeToBits (.pair t (qvecType t k)) (tr0 0, qvecPack fun i => tr0 (i + 1)))
        (qtypeToBits (.pair t (qvecType t k)) (tr1 0, qvecPack fun i => tr1 (i + 1)))
      rw [agreeOn_pair_iff]
      refine ⟨h 0 (Nat.zero_lt_succ k), ih _ _ fun idx hidx => h (idx + 1) (Nat.succ_lt_succ hidx)⟩

private theorem agree_of_qvecPack_agree {t : QType} (m : Fin t.size → Bool)
    (tr0 tr1 : Nat → t.interp) (k : Nat)
    (h : AgreeOn (qvecMask m k) (qtypeToBits (qvecType t k) (qvecPack (k := k) tr0))
      (qtypeToBits (qvecType t k) (qvecPack (k := k) tr1)))
    (idx : Nat) (hidx : idx < k) :
    AgreeOn m (qtypeToBits t (tr0 idx)) (qtypeToBits t (tr1 idx)) := by
  induction k generalizing tr0 tr1 idx with
  | zero => omega
  | succ k ih =>
      change AgreeOn (pairBitMask m (qvecMask m k))
        (qtypeToBits (.pair t (qvecType t k)) (tr0 0, qvecPack fun i => tr0 (i + 1)))
        (qtypeToBits (.pair t (qvecType t k)) (tr1 0, qvecPack fun i => tr1 (i + 1))) at h
      rw [agreeOn_pair_iff] at h
      cases idx with
      | zero => exact h.1
      | succ idx => exact ih _ _ h.2 idx (Nat.lt_of_succ_lt_succ hidx)

/-- Finite `K`-step BMC self-composition theorem (`<= std3`): if the combinational `K`-cycle
unrolling `qseqUnrollComb m K` passes self-composition (`selfCompMiter`), then `m` satisfies
`QuartzSeqTraceNonInterferenceK m p K` (`∀ t < K`, merged-input equality) even without needing a
1-step inductive register invariant. -/
theorem qseq_ct_kstep_of_unroll {In State Out : QType} (m : QSeqModule In State Out)
    (hwf : m.Wf) (K : Nat) {g : AigerSeq}
    (hc : compileWordToAigSeq (qseqUnrollComb m K).flatten = some g)
    (p : QSeqSecPartition In State Out)
    (hBound : 2 * scNodeBound (qcombToSeqAig (qseqUnrollComb m K)
      (qseqUnrollComb_wf m hwf K) hc (qseqUnrollPartition p K)) < 4294967296)
    (hm : MiterEquiv (selfCompMiter (qcombToSeqAig (qseqUnrollComb m K)
      (qseqUnrollComb_wf m hwf K) hc (qseqUnrollPartition p K)))) :
    (∀ s0 s1 : State.interp,
      p.agreeOnPubReg s0 s1 →
      ∀ (tr0 tr1 : Nat → In.interp) (t : Nat), t < K →
        (∀ idx, idx < K →
          AgreeOn p.publicInMask (qtypeToBits In (tr0 idx)) (qtypeToBits In (tr1 idx))) →
        AgreeOn p.publicOutMask (qtypeToBits Out (m.outAt s0 tr0 t))
          (qtypeToBits Out (m.outAt s1 tr1 t))) ∧
      (In.hasNoPadding = true → QuartzSeqTraceNonInterferenceK m p K) := by
  have hComb := (qcomb_ct_of_selfCompMiter (qseqUnrollComb m K) (qseqUnrollComb_wf m hwf K)
    hc (qseqUnrollPartition p K) hBound hm).2.1
  have hAgree : ∀ (s0 s1 : State.interp), p.agreeOnPubReg s0 s1 →
      ∀ (tr0 tr1 : Nat → In.interp) (t : Nat), t < K →
        (∀ idx, idx < K →
          AgreeOn p.publicInMask (qtypeToBits In (tr0 idx)) (qtypeToBits In (tr1 idx))) →
        AgreeOn p.publicOutMask (qtypeToBits Out (m.outAt s0 tr0 t))
          (qtypeToBits Out (m.outAt s1 tr1 t)) := by
    intro s0 s1 hReg tr0 tr1 t ht hTr
    have hIn : (qseqUnrollPartition p K).agreeOnPubIn (s0, qvecPack tr0) (s1, qvecPack tr1) := by
      change AgreeOn (pairBitMask p.pubRegMask (qvecMask p.publicInMask K)) _ _
      rw [agreeOn_pair_iff]
      exact ⟨hReg, qvecPack_agree p.publicInMask tr0 tr1 K hTr⟩
    have hOut := hComb (s0, qvecPack tr0) (s1, qvecPack tr1) hIn
    unfold QCombSecPartition.agreeOnPubOut qseqUnrollPartition at hOut
    dsimp only at hOut
    rw [qseqUnrollComb_eval, qseqUnrollComb_eval] at hOut
    exact agree_of_qvecPack_agree p.publicOutMask (m.outAt s0 tr0) (m.outAt s1 tr1) K hOut t ht
  refine ⟨hAgree, fun hnp s0 s1 _hs0 _hs1 hReg pubTr secTr1 secTr2 t ht => ?_⟩
  apply qcomb_maskPubOut_eq_of_agree p.toCombPartition
  apply hAgree s0 s1 hReg _ _ t ht
  intro idx _
  exact qcomb_mergeInputs_agreeOnPubIn p.toCombPartition hnp (pubTr idx) (secTr1 idx) (secTr2 idx)

/-! ## 7. Negative Checks: Counterexamples & Secret-Leak Witnesses (`<= std3`) -/

theorem checkMiterCexBool_sound (cm : CecMiter) (vals : List Bool)
    (h : checkMiterCexBool cm vals = true) : MiterNonEquiv cm := by
  unfold checkMiterCexBool at h
  simp only [List.any_eq_true, bne_iff_ne] at h
  rcases h with ⟨q, hqMem, hDiff⟩
  exact ⟨cexEnvOfList vals, ⟨q, hqMem, hDiff⟩⟩

/-- Negative check (`<= std3`): any `MiterNonEquiv` counterexample on the lowered combinational
self-composition miter produces a `SelfCompLeak` and, when `In.hasNoPadding = true`, explicit
inputs `(x0, x1)` agreeing on `publicInMask` that leak on `publicOutMask` (falsifying both
`QuartzCombAgreeNonInterference` and, when `Out.hasNoPadding = true` and `p.coversInputs`,
`QuartzCombNonInterference`). -/
theorem qcomb_leak_of_selfCompMiter_cex {In Out : QType} (q : QCombModule In Out) (hwf : q.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq q.flatten = some g)
    (p : QCombSecPartition In Out)
    (hBound : 2 * scNodeBound (qcombToSeqAig q hwf hc p) < 4294967296)
    (hne : MiterNonEquiv (selfCompMiter (qcombToSeqAig q hwf hc p))) :
    Nonempty (SelfCompLeak q.flatten.toSeqCircuit (p.toSecPartition q)) ∧
      (In.hasNoPadding = true →
        ∃ x0 x1 : In.interp,
          p.agreeOnPubIn x0 x1 ∧ ¬ p.agreeOnPubOut (q.eval x0) (q.eval x1)) ∧
      (In.hasNoPadding = true → ¬ QuartzCombAgreeNonInterference q p) ∧
      (In.hasNoPadding = true → Out.hasNoPadding = true →
        ∃ x0 x1 : In.interp,
          p.agreeOnPubIn x0 x1 ∧ p.maskPubOut (q.eval x0) ≠ p.maskPubOut (q.eval x1)) ∧
      (In.hasNoPadding = true → Out.hasNoPadding = true → p.coversInputs →
        ¬ QuartzCombNonInterference q p) := by
  have hLeak : Nonempty (SelfCompLeak q.flatten.toSeqCircuit (p.toSecPartition q)) :=
    selfCompMiter_cex_implies_leak (qcombToSeqAig q hwf hc p) hBound hne
  have hEx : In.hasNoPadding = true →
      ∃ x0 x1 : In.interp, p.agreeOnPubIn x0 x1 ∧ ¬ p.agreeOnPubOut (q.eval x0) (q.eval x1) := by
    intro hIn
    rcases hLeak with ⟨lk⟩
    cases hlk : lk.leak with
    | obsOut j hj hDiff =>
        let x0 := qtypeOfBits In (Bits.cast (by simp [WordModule.toSeqCircuit]) lk.inp0)
        let x1 := qtypeOfBits In (Bits.cast (by simp [WordModule.toSeqCircuit]) lk.inp1)
        have h0 : qtypeToBits In x0 = Bits.cast (by simp [WordModule.toSeqCircuit]) lk.inp0 :=
          qtypeToBits_qtypeOfBits In hIn _
        have h1 : qtypeToBits In x1 = Bits.cast (by simp [WordModule.toSeqCircuit]) lk.inp1 :=
          qtypeToBits_qtypeOfBits In hIn _
        have hc0 : Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In x0) = lk.inp0 := by
          rw [h0]; funext idx; exact congrArg lk.inp0 (Fin.ext rfl)
        have hc1 : Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits In x1) = lk.inp1 := by
          rw [h1]; funext idx; exact congrArg lk.inp1 (Fin.ext rfl)
        refine ⟨x0, x1, ?_, ?_⟩
        · intro i hi
          rw [h0, h1]
          exact lk.pubPI_agree ⟨i.val, Nat.lt_of_lt_of_eq i.isLt
            (by simp [WordModule.toSeqCircuit])⟩ hi
        · intro hOutAg
          have hjOut : j.val < Out.size := by
            have := j.isLt; simp [WordModule.toSeqCircuit] at this; omega
          have hPubJ : p.publicOutMask ⟨j.val, hjOut⟩ = true := by
            simpa [QCombSecPartition.toSecPartition] using hj
          have hBitOut := hOutAg ⟨j.val, hjOut⟩ hPubJ
          have hE0 := congrFun (qcomb_flatten_toSeqCircuit_out_bits q hwf x0 lk.s0) ⟨j.val, hjOut⟩
          have hE1 := congrFun (qcomb_flatten_toSeqCircuit_out_bits q hwf x1 lk.s1) ⟨j.val, hjOut⟩
          rw [hc0] at hE0
          rw [hc1] at hE1
          have hF0 : q.flatten.toSeqCircuit.outFn lk.inp0 lk.s0
              ⟨j.val, by simp [WordModule.toSeqCircuit]; exact hjOut⟩ =
              q.flatten.toSeqCircuit.outFn lk.inp0 lk.s0 j :=
            congrArg _ (Fin.ext rfl)
          have hF1 : q.flatten.toSeqCircuit.outFn lk.inp1 lk.s1
              ⟨j.val, by simp [WordModule.toSeqCircuit]; exact hjOut⟩ =
              q.flatten.toSeqCircuit.outFn lk.inp1 lk.s1 j :=
            congrArg _ (Fin.ext rfl)
          exact hDiff (hF0.symm.trans (hE0.trans (hBitOut.trans (hE1.symm.trans hF1))))
    | pubNextReg r _ =>
        exact absurd r.isLt (by simp [WordModule.toSeqCircuit])
  refine ⟨hLeak, hEx, ?_, ?_, ?_⟩
  · intro hIn hAg
    rcases hEx hIn with ⟨x0, x1, hInEq, hOutNe⟩
    exact hOutNe (hAg x0 x1 hInEq)
  · intro hIn hOut
    rcases hEx hIn with ⟨x0, x1, hInEq, hOutNe⟩
    exact ⟨x0, x1, hInEq, fun hMaskEq =>
      hOutNe (qcomb_agreeOnPubOut_of_maskPubOut_eq p hOut hMaskEq)⟩
  · intro hIn hOut hCov hCT
    rcases hEx hIn with ⟨x0, x1, hInEq, hOutNe⟩
    have hm0 : p.mergeInputs x0 x0 = x0 := by
      unfold QCombSecPartition.mergeInputs
      have hb : mergePubSecBits p.publicInMask p.secretInMask
          (qtypeToBits In x0) (qtypeToBits In x0) = qtypeToBits In x0 := by
        funext i
        dsimp only [mergePubSecBits]
        rcases hCov i with hp | hs
        · simp [hp]
        · by_cases hp : p.publicInMask i = true
          · simp [hp]
          · simp [hp, hs]
      rw [hb]
      exact qtypeOfBits_qtypeToBits In x0
    have hm1 : p.mergeInputs x0 x1 = x1 := by
      unfold QCombSecPartition.mergeInputs
      have hb : mergePubSecBits p.publicInMask p.secretInMask
          (qtypeToBits In x0) (qtypeToBits In x1) = qtypeToBits In x1 := by
        funext i
        dsimp only [mergePubSecBits]
        by_cases hp : p.publicInMask i = true
        · simp [hp, hInEq i hp]
        · have hs : p.secretInMask i = true := by
            rcases hCov i with h | h
            · exact absurd h hp
            · exact h
          simp [hp, hs]
      rw [hb]
      exact qtypeOfBits_qtypeToBits In x1
    have hEq := hCT x0 x0 x1
    rw [hm0, hm1] at hEq
    exact hOutNe (qcomb_agreeOnPubOut_of_maskPubOut_eq p hOut hEq)

/-- Direct Boolean counterexample endpoint (`checkMiterCexBool`) for combinational leak tests
(`<= std3`). -/
theorem qcomb_leak_of_checkMiterCexBool {In Out : QType} (q : QCombModule In Out) (hwf : q.Wf)
    {g : AigerSeq} (hc : compileWordToAigSeq q.flatten = some g)
    (p : QCombSecPartition In Out)
    (hBound : 2 * scNodeBound (qcombToSeqAig q hwf hc p) < 4294967296)
    (vals : List Bool)
    (hcex : checkMiterCexBool (selfCompMiter (qcombToSeqAig q hwf hc p)) vals = true) :
    Nonempty (SelfCompLeak q.flatten.toSeqCircuit (p.toSecPartition q)) ∧
      (In.hasNoPadding = true → ¬ QuartzCombAgreeNonInterference q p) ∧
      (In.hasNoPadding = true → Out.hasNoPadding = true →
        ∃ x0 x1 : In.interp,
          p.agreeOnPubIn x0 x1 ∧ p.maskPubOut (q.eval x0) ≠ p.maskPubOut (q.eval x1)) :=
  let h := qcomb_leak_of_selfCompMiter_cex q hwf hc p hBound
    (checkMiterCexBool_sound _ vals hcex)
  ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Negative check (`<= std3`) for sequential modules: `MiterNonEquiv` yields a concrete
`SelfCompLeak` on `(flattenQSeq m).toSeqCircuit`. -/
theorem qseq_leak_of_selfCompMiter_cex {In State Out : QType} (m : QSeqModule In State Out)
    (hwf : m.Wf) {g : AigerSeq} (hc : compileWordToAigSeq (flattenQSeq m) = some g)
    (p : QSeqSecPartition In State Out)
    (hBound : 2 * scNodeBound (qseqToSeqAig m hwf hc p) < 4294967296)
    (hne : MiterNonEquiv (selfCompMiter (qseqToSeqAig m hwf hc p))) :
    Nonempty (SelfCompLeak (flattenQSeq m).toSeqCircuit (p.toQSecPartition.toSecPartition m)) :=
  selfCompMiter_cex_implies_leak (qseqToSeqAig m hwf hc p) hBound hne

/-- Negative check (`<= std3`) for inductive-invariant sequential self-composition:
`MiterNonEquiv` yields a concrete `SelfCompLeakWithInv` witness. -/
theorem qseq_leak_of_selfCompMiterWithInv_cex {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf) {g : AigerSeq}
    (hc : compileWordToAigSeq (flattenQSeq m) = some g)
    (p : QSeqSecPartition In State Out)
    {Inv : Bits (flattenQSeq m).toSeqCircuit.nReg →
           Bits (flattenQSeq m).toSeqCircuit.nReg → Prop}
    (inv : InvAig (flattenQSeq m).toSeqCircuit Inv)
    (hBound : 2 * scNodeBound (qseqToSeqAig m hwf hc p) inv.aig.nodes.size < 4294967296)
    (hne : MiterNonEquiv (selfCompMiterWithInv (qseqToSeqAig m hwf hc p) inv)) :
    Nonempty (SelfCompLeakWithInv (flattenQSeq m).toSeqCircuit
      (p.toQSecPartition.toSecPartition m) Inv) :=
  selfCompMiterWithInv_cex_implies_leak (qseqToSeqAig m hwf hc p) inv hBound hne

/-! ## 8. Composition with `QuartzCec`: Netlist Constant-Time Inheritance (`<= std3`) -/

/-- Generic combinational constant-time transfer (`<= std3`): if a structural gate-level
netlist `nl : ElabNetlist` evaluates bit-exact to `q.eval` (established via `QuartzCec` OR
`AriscaBridge`) and `q` is constant-time under `(publicInMask, secretInMask, publicOutMask)`,
then `nl` automatically inherits `NetlistCombNonInterference nl p hIn hOut`. -/
theorem elabNetlist_ct_of_combEq {In Out : QType} (q : QCombModule In Out)
    (p : QCombSecPartition In Out) (hInNp : In.hasNoPadding = true)
    (hOutNp : Out.hasNoPadding = true) (hCT : QuartzCombAgreeNonInterference q p)
    {nl : ElabNetlist} (hIn : nl.piIds.size = In.size) (hOut : nl.poSigs.size = Out.size)
    (hEq : ∀ (x : In.interp) (st : Bits nl.flops.size),
      qtypeOfBits Out (Bits.cast hOut
        (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st)) = q.eval x) :
    NetlistCombNonInterference nl p hIn hOut := by
  have hAgree : ∀ (inp0 inp1 : Bits nl.piIds.size) (st0 st1 : Bits nl.flops.size),
      AgreeOn p.publicInMask (Bits.cast hIn inp0) (Bits.cast hIn inp1) →
      AgreeOn p.publicOutMask (Bits.cast hOut (evalNetlistOut nl inp0 st0))
        (Bits.cast hOut (evalNetlistOut nl inp1 st1)) := by
    intro inp0 inp1 st0 st1 hPI
    let x0 := qtypeOfBits In (Bits.cast hIn inp0)
    let x1 := qtypeOfBits In (Bits.cast hIn inp1)
    have hx0 : qtypeToBits In x0 = Bits.cast hIn inp0 := qtypeToBits_qtypeOfBits In hInNp _
    have hx1 : qtypeToBits In x1 = Bits.cast hIn inp1 := qtypeToBits_qtypeOfBits In hInNp _
    have hc0 : Bits.cast hIn.symm (qtypeToBits In x0) = inp0 := by
      rw [hx0]; funext i; exact congrArg inp0 (Fin.ext rfl)
    have hc1 : Bits.cast hIn.symm (qtypeToBits In x1) = inp1 := by
      rw [hx1]; funext i; exact congrArg inp1 (Fin.ext rfl)
    have he0 := hEq x0 st0
    have he1 := hEq x1 st1
    rw [hc0] at he0
    rw [hc1] at he1
    have hOutQ := hCT x0 x1 (by unfold QCombSecPartition.agreeOnPubIn; rw [hx0, hx1]; exact hPI)
    have hy0 : qtypeToBits Out (q.eval x0) = Bits.cast hOut (evalNetlistOut nl inp0 st0) := by
      rw [← he0, qtypeToBits_qtypeOfBits Out hOutNp]
    have hy1 : qtypeToBits Out (q.eval x1) = Bits.cast hOut (evalNetlistOut nl inp1 st1) := by
      rw [← he1, qtypeToBits_qtypeOfBits Out hOutNp]
    rw [← hy0, ← hy1]
    exact hOutQ
  refine ⟨hAgree, fun pub sec1 sec2 st1 st2 hnp => ?_⟩
  apply qcomb_maskPubOut_eq_of_agree p
  have hIn12 := qcomb_mergeInputs_agreeOnPubIn p hnp pub sec1 sec2
  have hc1 : Bits.cast hIn (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec1))) =
      qtypeToBits In (p.mergeInputs pub sec1) := by
    funext i; exact congrArg (qtypeToBits In (p.mergeInputs pub sec1)) (Fin.ext rfl)
  have hc2 : Bits.cast hIn (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec2))) =
      qtypeToBits In (p.mergeInputs pub sec2) := by
    funext i; exact congrArg (qtypeToBits In (p.mergeInputs pub sec2)) (Fin.ext rfl)
  have hA := hAgree
    (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec1)))
    (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec2))) st1 st2
    (by rw [hc1, hc2]; exact hIn12)
  have hb1 : qtypeToBits Out (qtypeOfBits Out (Bits.cast hOut
      (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec1))) st1))) =
      Bits.cast hOut (evalNetlistOut nl
        (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec1))) st1) :=
    qtypeToBits_qtypeOfBits Out hOutNp _
  have hb2 : qtypeToBits Out (qtypeOfBits Out (Bits.cast hOut
      (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec2))) st2))) =
      Bits.cast hOut (evalNetlistOut nl
        (Bits.cast hIn.symm (qtypeToBits In (p.mergeInputs pub sec2))) st2) :=
    qtypeToBits_qtypeOfBits Out hOutNp _
  unfold QCombSecPartition.agreeOnPubOut
  rw [hb1, hb2]
  exact hA

/-- End-to-end `QuartzCec` + `SelfCompBridge` combinational composition (`<= std3`):
an elaborated structural netlist `nl` proved CEC-equivalent to a constant-time Quartz reference
circuit `q` automatically inherits `NetlistCombNonInterference nl p hIn hOut`. -/
theorem elabNetlist_ct_of_quartzCec {In Out : QType} (q : QCombModule In Out) (hwf : q.Wf)
    (hInNp : In.hasNoPadding = true) (hOutNp : Out.hasNoPadding = true)
    (p : QCombSecPartition In Out)
    {gSc : AigerSeq} (hcSc : compileWordToAigSeq q.flatten = some gSc)
    (hBound : 2 * scNodeBound (qcombToSeqAig q hwf hcSc p) < 4294967296)
    (hpWfSc : checkCecProbWf (cecProbOfMiter
      (selfCompMiter (qcombToSeqAig q hwf hcSc p))) = true)
    (fuelSc : Nat) (stepsSc : List Cec.FraigStep)
    (hverSc : Cec.verifyCecFraig fuelSc
      (cecProbOfMiter (selfCompMiter (qcombToSeqAig q hwf hcSc p))) stepsSc = true)
    {gCec : AigerSeq} (hcCec : compileWordToAigSeq (flattenQFns q.body) = some gCec)
    {nl : ElabNetlist} (hnlWf : checkElabWf nl = true) {aig : Bitblast.Ref.Aig}
    {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = Except.ok (aig, nextLits, outLits))
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = 0)
    (hOut : nl.poSigs.size = Out.size)
    (hchk : checkMergePairWf gCec.toAig gCec.outs.toList aig outLits.toList = true)
    (fuelCec : Nat) (stepsCec : List Cec.FraigStep)
    (hverCec : Cec.verifyCecFraig fuelCec
      (mergeMiterProb gCec.toAig gCec.outs.toList aig outLits.toList) stepsCec = true) :
    QuartzCombAgreeNonInterference q p ∧ QuartzCombNonInterference q p ∧
      NetlistCombNonInterference nl p hIn hOut := by
  have hQ := qcomb_ct_of_fraig q hwf hcSc p hBound hpWfSc fuelSc stepsSc hverSc
  have hEq : ∀ (x : In.interp) (st : Bits nl.flops.size),
      qtypeOfBits Out (Bits.cast hOut
        (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st)) = q.eval x :=
    fun x st => quartzComb_eq_netlist q.body hwf hcCec hnlWf hlow hIn hReg hOut hchk
      fuelCec stepsCec hverCec x st
  exact ⟨hQ.2.1, hQ.2.2 hInNp, elabNetlist_ct_of_combEq q p hInNp hOutNp hQ.2.1 hIn hOut hEq⟩

/-- End-to-end `QuartzCec` + `SelfCompBridge` combinational composition onto a parsed & lowered
structural `NetlistModule` (`lowerNetlist vmod lib = .ok lc`, `<= std3`). -/
theorem loweredNetlist_ct_of_quartzCec {In Out : QType} (q : QCombModule In Out) (hwf : q.Wf)
    (hInNp : In.hasNoPadding = true) (hOutNp : Out.hasNoPadding = true)
    (p : QCombSecPartition In Out)
    {gSc : AigerSeq} (hcSc : compileWordToAigSeq q.flatten = some gSc)
    (hBound : 2 * scNodeBound (qcombToSeqAig q hwf hcSc p) < 4294967296)
    (hpWfSc : checkCecProbWf (cecProbOfMiter
      (selfCompMiter (qcombToSeqAig q hwf hcSc p))) = true)
    (fuelSc : Nat) (stepsSc : List Cec.FraigStep)
    (hverSc : Cec.verifyCecFraig fuelSc
      (cecProbOfMiter (selfCompMiter (qcombToSeqAig q hwf hcSc p))) stepsSc = true)
    {gCec : AigerSeq} (hcCec : compileWordToAigSeq (flattenQFns q.body) = some gCec)
    {vmod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlow : lowerNetlist vmod lib = Except.ok lc)
    (hIn : lc.elabNet.piIds.size = In.size) (hReg : lc.elabNet.flops.size = 0)
    (hOut : lc.elabNet.poSigs.size = Out.size)
    (hchk : checkMergePairWf gCec.toAig gCec.outs.toList lc.aig lc.outLits.toList = true)
    (fuelCec : Nat) (stepsCec : List Cec.FraigStep)
    (hverCec : Cec.verifyCecFraig fuelCec
      (mergeMiterProb gCec.toAig gCec.outs.toList lc.aig lc.outLits.toList) stepsCec = true) :
    QuartzCombAgreeNonInterference q p ∧ QuartzCombNonInterference q p ∧
      NetlistCombNonInterference lc.elabNet p hIn hOut := by
  have hQ := qcomb_ct_of_fraig q hwf hcSc p hBound hpWfSc fuelSc stepsSc hverSc
  have hEq : ∀ (x : In.interp) (st : Bits lc.elabNet.flops.size),
      qtypeOfBits Out (Bits.cast hOut
        (evalNetlistOut lc.elabNet (Bits.cast hIn.symm (qtypeToBits In x)) st)) = q.eval x :=
    fun x st => quartzComb_eq_loweredNetlist q.body hwf hcCec hlow hIn hReg hOut hchk
      fuelCec stepsCec hverCec x st
  exact ⟨hQ.2.1, hQ.2.2 hInNp, elabNetlist_ct_of_combEq q p hInNp hOutNp hQ.2.1 hIn hOut hEq⟩

/-- General `TraceEquiv`-based noninterference transfer (`<= std3`): if `impl` is `TraceEquiv`
to `gold` and `gold` satisfies `TraceNonInterference gold pGold`, then `impl` inherits
`TraceNonInterference impl pImpl` along any compatible register/assumption lifting. -/
theorem seqCircuit_traceNI_of_traceEquiv {gold impl : SeqCircuit}
    {hIn : impl.nIn = gold.nIn} {hOut : impl.nOut = gold.nOut}
    {R0 : Bits gold.nReg → Bits impl.nReg → Prop}
    (hTE : TraceEquiv gold impl hIn hOut R0)
    {pGold : SecPartition gold} {pImpl : SecPartition impl}
    (hNI : TraceNonInterference gold pGold)
    (hPubIn : ∀ i : Fin impl.nIn, pImpl.pubPI i = pGold.pubPI (Fin.cast hIn i))
    (hObsOut : ∀ j : Fin impl.nOut, pImpl.obsPO j = pGold.obsPO (Fin.cast hOut j))
    (hLiftReg : ∀ sI0 sI1 : Bits impl.nReg, impl.initOk sI0 → impl.initOk sI1 →
      AgreeOn pImpl.pubReg sI0 sI1 →
      ∃ sG0 sG1 : Bits gold.nReg,
        gold.initOk sG0 ∧ gold.initOk sG1 ∧ R0 sG0 sI0 ∧ R0 sG1 sI1 ∧
          AgreeOn pGold.pubReg sG0 sG1)
    (hLiftAss : ∀ sG0 sI0 trI,
      gold.initOk sG0 → impl.initOk sI0 → R0 sG0 sI0 →
      (∀ t, impl.assume (trI t) (stateAt impl sI0 trI t)) →
      (∀ t, pImpl.pubAssume (trI t) (stateAt impl sI0 trI t)) →
      (∀ t, gold.assume (Bits.cast hIn (trI t))
              (stateAt gold sG0 (fun k => Bits.cast hIn (trI k)) t) ∧
            pGold.pubAssume (Bits.cast hIn (trI t))
              (stateAt gold sG0 (fun k => Bits.cast hIn (trI k)) t))) :
    TraceNonInterference impl pImpl := by
  intro sI0 sI1 hI0 hI1 hRegI _ trI0 trI1 hPII hAI0 hAI1 hPI0 hPI1 t
  rcases hLiftReg sI0 sI1 hI0 hI1 hRegI with ⟨sG0, sG1, hG0, hG1, hR0, hR1, hRegG⟩
  let trG0 : Nat → Bits gold.nIn := fun k => Bits.cast hIn (trI0 k)
  let trG1 : Nat → Bits gold.nIn := fun k => Bits.cast hIn (trI1 k)
  have hPIG : ∀ k, AgreeOn pGold.pubPI (trG0 k) (trG1 k) := by
    intro k i hi
    have hpi : pImpl.pubPI (Fin.cast hIn.symm i) = true := by
      rw [hPubIn]
      have hc : Fin.cast hIn (Fin.cast hIn.symm i) = i := Fin.ext rfl
      rw [hc]; exact hi
    exact hPII k (Fin.cast hIn.symm i) hpi
  have hL0 := hLiftAss sG0 sI0 trI0 hG0 hI0 hR0 hAI0 hPI0
  have hL1 := hLiftAss sG1 sI1 trI1 hG1 hI1 hR1 hAI1 hPI1
  have hOutG := hNI sG0 sG1 hG0 hG1 hRegG trivial trG0 trG1 hPIG
    (fun k => (hL0 k).1) (fun k => (hL1 k).1) (fun k => (hL0 k).2) (fun k => (hL1 k).2) t
  have hFun0 : (fun j => Bits.cast hIn.symm (trG0 j)) = trI0 :=
    funext fun j => funext fun idx => congrArg (trI0 j) (Fin.ext rfl)
  have hFun1 : (fun j => Bits.cast hIn.symm (trG1 j)) = trI1 :=
    funext fun j => funext fun idx => congrArg (trI1 j) (Fin.ext rfl)
  have hTr0 := hTE sG0 sI0 hG0 hI0 hR0 trG0 (fun k => (hL0 k).1)
    (fun k => by
      change impl.assume (Bits.cast hIn.symm (trG0 k))
        (stateAt impl sI0 (fun j => Bits.cast hIn.symm (trG0 j)) k)
      rw [hFun0]; exact hAI0 k) t
  have hTr1 := hTE sG1 sI1 hG1 hI1 hR1 trG1 (fun k => (hL1 k).1)
    (fun k => by
      change impl.assume (Bits.cast hIn.symm (trG1 k))
        (stateAt impl sI1 (fun j => Bits.cast hIn.symm (trG1 j)) k)
      rw [hFun1]; exact hAI1 k) t
  rw [hFun0] at hTr0
  rw [hFun1] at hTr1
  intro j hj
  have hOutBit := hOutG (Fin.cast hOut j) (by rw [← hObsOut]; exact hj)
  have h0 := congrFun hTr0 (Fin.cast hOut j)
  have h1 := congrFun hTr1 (Fin.cast hOut j)
  have hj0 : Bits.cast hOut (runTrace impl sI0 trI0 t).2 (Fin.cast hOut j) =
      (runTrace impl sI0 trI0 t).2 j := congrArg (runTrace impl sI0 trI0 t).2 (Fin.ext rfl)
  have hj1 : Bits.cast hOut (runTrace impl sI1 trI1 t).2 (Fin.cast hOut j) =
      (runTrace impl sI1 trI1 t).2 j := congrArg (runTrace impl sI1 trI1 t).2 (Fin.ext rfl)
  rw [← hj0, h0, hOutBit, ← h1, hj1]

private theorem withQuartzReset_stateAt {In State Out : QType} (m : QSeqModule In State Out)
    (circ : SeqCircuit) (hReg : (flattenQSeq m).toSeqCircuit.nReg = circ.nReg)
    (s0 : Bits circ.nReg) (tr : Nat → Bits circ.nIn) :
    ∀ k : Nat, stateAt (withQuartzReset m circ hReg) s0 tr k = stateAt circ s0 tr k
  | 0 => rfl
  | k + 1 => by
      change (withQuartzReset m circ hReg).nextState (tr k)
          (stateAt (withQuartzReset m circ hReg) s0 tr k) =
        circ.nextState (tr k) (stateAt circ s0 tr k)
      rw [withQuartzReset_stateAt m circ hReg s0 tr k]
      rfl

private theorem withQuartzReset_runTrace_snd {In State Out : QType}
    (m : QSeqModule In State Out) (circ : SeqCircuit)
    (hReg : (flattenQSeq m).toSeqCircuit.nReg = circ.nReg)
    (s0 : Bits circ.nReg) (tr : Nat → Bits circ.nIn) (k : Nat) :
    (runTrace (withQuartzReset m circ hReg) s0 tr k).2 = (runTrace circ s0 tr k).2 := by
  change (withQuartzReset m circ hReg).outFn (tr k)
      (stateAt (withQuartzReset m circ hReg) s0 tr k) =
    circ.outFn (tr k) (stateAt circ s0 tr k)
  rw [withQuartzReset_stateAt m circ hReg s0 tr k]
  rfl

private theorem flatCircuit_seq_traceNI_transfer {In State Out : QType}
    (m : QSeqModule In State Out) (p : QSeqSecPartition In State Out)
    (circ : SeqCircuit) (hInC : circ.nIn = In.size) (hRegC : circ.nReg = State.size)
    (hOutC : circ.nOut = Out.size)
    (hInitNil : circ.initOk = fun _ => True) (hAssNil : circ.assume = fun _ _ => True)
    {hInTE : circ.nIn = (flattenQSeq m).toSeqCircuit.nIn}
    {hOutTE : circ.nOut = (flattenQSeq m).toSeqCircuit.nOut}
    (hRegTE : (flattenQSeq m).toSeqCircuit.nReg = circ.nReg)
    (hTE : TraceEquiv (flattenQSeq m).toSeqCircuit circ hInTE hOutTE
      (fun sG sI => Bits.cast hRegTE.symm sI = sG))
    (hNI : TraceNonInterference (flattenQSeq m).toSeqCircuit (p.toQSecPartition.toSecPartition m))
    (hOutEq : Out.hasNoPadding = true) :
    TraceNonInterference (withQuartzReset m circ hRegTE)
        (p.toCircuitSecPartition (withQuartzReset m circ hRegTE) hInC hRegC hOutC) ∧
      NetlistSeqTraceNonInterference circ p m hInC hRegC hOutC := by
  let circR := withQuartzReset m circ hRegTE
  have hTE' : TraceEquiv (flattenQSeq m).toSeqCircuit circR hInTE hOutTE
      (fun sG sI => Bits.cast hRegTE.symm sI = sG) := by
    intro sG0 sI0 hG0 _ hR0 tr trI hA1 _ t
    have hOut := hTE sG0 sI0 hG0 (by rw [hInitNil]; trivial) hR0 tr hA1
      (fun _ => by rw [hAssNil]; trivial) t
    change Bits.cast hOutTE (runTrace (withQuartzReset m circ hRegTE) sI0 trI t).2 =
      (runTrace (flattenQSeq m).toSeqCircuit sG0 tr t).2
    rw [withQuartzReset_runTrace_snd m circ hRegTE sI0 trI t]
    exact hOut
  have hCircNI : TraceNonInterference circR
      (p.toCircuitSecPartition circR hInC hRegC hOutC) := by
    refine seqCircuit_traceNI_of_traceEquiv hTE' hNI ?_ ?_ ?_ ?_
    · intro i
      dsimp [QSeqSecPartition.toCircuitSecPartition, QSecPartition.toSecPartition]
      exact congrArg p.publicInMask (Fin.ext rfl)
    · intro j
      dsimp [QSeqSecPartition.toCircuitSecPartition, QSecPartition.toSecPartition]
      exact congrArg p.publicOutMask (Fin.ext rfl)
    · intro sI0 sI1 hI0 hI1 hRegI
      refine ⟨Bits.cast hRegTE.symm sI0, Bits.cast hRegTE.symm sI1, hI0, hI1, rfl, rfl, ?_⟩
      intro r hr
      have hrLt : r.val < circR.nReg := by
        change r.val < circ.nReg
        rw [← hRegTE]; exact r.isLt
      have hrC : p.pubRegMask (Fin.cast hRegC ⟨r.val, hrLt⟩) = true := by
        have hEqIdx : (Fin.cast hRegC ⟨r.val, hrLt⟩ : Fin State.size) =
            ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (by simp [WordModule.toSeqCircuit])⟩ :=
          Fin.ext rfl
        rw [hEqIdx]; exact hr
      exact hRegI ⟨r.val, hrLt⟩ hrC
    · intro sG0 sI0 trI _ _ _ _ _ t
      exact ⟨(fun c hc => by cases hc), trivial⟩
  refine ⟨hCircNI, ?_, ?_⟩
  · intro s0 s1 tr0 tr1 hs0 hs1 hReg hPI t
    have hCast0 : Bits.cast hRegTE.symm (Bits.cast hRegC.symm (qtypeToBits State s0)) =
        Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits State s0) := by
      funext r; exact congrArg (qtypeToBits State s0) (Fin.ext rfl)
    have hCast1 : Bits.cast hRegTE.symm (Bits.cast hRegC.symm (qtypeToBits State s1)) =
        Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits State s1) := by
      funext r; exact congrArg (qtypeToBits State s1) (Fin.ext rfl)
    have hInit0 : circR.initOk (Bits.cast hRegC.symm (qtypeToBits State s0)) :=
      (congrArg (flattenQSeq m).toSeqCircuit.initOk hCast0).mpr
        (flattenQSeq_toSeqCircuit_initOk m s0 hs0)
    have hInit1 : circR.initOk (Bits.cast hRegC.symm (qtypeToBits State s1)) :=
      (congrArg (flattenQSeq m).toSeqCircuit.initOk hCast1).mpr
        (flattenQSeq_toSeqCircuit_initOk m s1 hs1)
    have hReg0 : AgreeOn (p.toCircuitSecPartition circR hInC hRegC hOutC).pubReg
        (Bits.cast hRegC.symm (qtypeToBits State s0))
        (Bits.cast hRegC.symm (qtypeToBits State s1)) := by
      intro r hr
      exact hReg (Fin.cast hRegC r) hr
    have hPI0 : ∀ k, AgreeOn (p.toCircuitSecPartition circR hInC hRegC hOutC).pubPI
        (Bits.cast hInC.symm (qtypeToBits In (tr0 k)))
        (Bits.cast hInC.symm (qtypeToBits In (tr1 k))) := by
      intro k i hi
      exact hPI k (Fin.cast hInC i) hi
    have hAss0 : ∀ k, circR.assume (Bits.cast hInC.symm (qtypeToBits In (tr0 k)))
        (stateAt circR (Bits.cast hRegC.symm (qtypeToBits State s0))
          (fun j => Bits.cast hInC.symm (qtypeToBits In (tr0 j))) k) := by
      intro k; rw [show circR.assume = circ.assume from rfl, hAssNil]; trivial
    have hAss1 : ∀ k, circR.assume (Bits.cast hInC.symm (qtypeToBits In (tr1 k)))
        (stateAt circR (Bits.cast hRegC.symm (qtypeToBits State s1))
          (fun j => Bits.cast hInC.symm (qtypeToBits In (tr1 j))) k) := by
      intro k; rw [show circR.assume = circ.assume from rfl, hAssNil]; trivial
    have hOut := hCircNI _ _ hInit0 hInit1 hReg0 trivial _ _ hPI0 hAss0 hAss1
      (fun _ => trivial) (fun _ => trivial) t
    have hRt0 := withQuartzReset_runTrace_snd m circ hRegTE
      (Bits.cast hRegC.symm (qtypeToBits State s0))
      (fun j => Bits.cast hInC.symm (qtypeToBits In (tr0 j))) t
    have hRt1 := withQuartzReset_runTrace_snd m circ hRegTE
      (Bits.cast hRegC.symm (qtypeToBits State s1))
      (fun j => Bits.cast hInC.symm (qtypeToBits In (tr1 j))) t
    intro j hj
    have hEqOut : Fin.cast hOutC (Fin.cast hOutC.symm j) = j := Fin.ext rfl
    have hBit := hOut (Fin.cast hOutC.symm j) (by
      dsimp [QSeqSecPartition.toCircuitSecPartition]
      exact (congrArg p.publicOutMask hEqOut).trans hj)
    have hL := congrFun hRt0 (Fin.cast hOutC.symm j)
    have hR := congrFun hRt1 (Fin.cast hOutC.symm j)
    exact hL.symm.trans (hBit.trans hR)
  · intro s0 s1 pubTr secTr1 secTr2 t hInNp hs0 hs1 hReg
    apply qcomb_maskPubOut_eq_of_agree p.toCombPartition
    have hIn12 : ∀ k, AgreeOn p.publicInMask
        (qtypeToBits In (p.mergeInputs (pubTr k) (secTr1 k)))
        (qtypeToBits In (p.mergeInputs (pubTr k) (secTr2 k))) :=
      fun k => qcomb_mergeInputs_agreeOnPubIn p.toCombPartition hInNp
        (pubTr k) (secTr1 k) (secTr2 k)
    have hCast0 : Bits.cast hRegTE.symm (Bits.cast hRegC.symm (qtypeToBits State s0)) =
        Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits State s0) := by
      funext r; exact congrArg (qtypeToBits State s0) (Fin.ext rfl)
    have hCast1 : Bits.cast hRegTE.symm (Bits.cast hRegC.symm (qtypeToBits State s1)) =
        Bits.cast (by simp [WordModule.toSeqCircuit]) (qtypeToBits State s1) := by
      funext r; exact congrArg (qtypeToBits State s1) (Fin.ext rfl)
    have hA := hCircNI
      (Bits.cast hRegC.symm (qtypeToBits State s0))
      (Bits.cast hRegC.symm (qtypeToBits State s1))
      ((congrArg (flattenQSeq m).toSeqCircuit.initOk hCast0).mpr
        (flattenQSeq_toSeqCircuit_initOk m s0 hs0))
      ((congrArg (flattenQSeq m).toSeqCircuit.initOk hCast1).mpr
        (flattenQSeq_toSeqCircuit_initOk m s1 hs1))
      (fun r hr => hReg (Fin.cast hRegC r) hr) trivial
      (fun k => Bits.cast hInC.symm (qtypeToBits In (p.mergeInputs (pubTr k) (secTr1 k))))
      (fun k => Bits.cast hInC.symm (qtypeToBits In (p.mergeInputs (pubTr k) (secTr2 k))))
      (fun k i hi => hIn12 k (Fin.cast hInC i) hi)
      (fun _ => by rw [show circR.assume = circ.assume from rfl, hAssNil]; trivial)
      (fun _ => by rw [show circR.assume = circ.assume from rfl, hAssNil]; trivial)
      (fun _ => trivial) (fun _ => trivial) t
    have hRt1 := withQuartzReset_runTrace_snd m circ hRegTE
      (Bits.cast hRegC.symm (qtypeToBits State s0))
      (fun k => Bits.cast hInC.symm (qtypeToBits In (p.mergeInputs (pubTr k) (secTr1 k)))) t
    have hRt2 := withQuartzReset_runTrace_snd m circ hRegTE
      (Bits.cast hRegC.symm (qtypeToBits State s1))
      (fun k => Bits.cast hInC.symm (qtypeToBits In (p.mergeInputs (pubTr k) (secTr2 k)))) t
    unfold QCombSecPartition.agreeOnPubOut QSeqSecPartition.toCombPartition
    rw [qtypeToBits_qtypeOfBits Out hOutEq, qtypeToBits_qtypeOfBits Out hOutEq]
    intro j hj
    have hEqOut : Fin.cast hOutC (Fin.cast hOutC.symm j) = j := Fin.ext rfl
    have hBit := hA (Fin.cast hOutC.symm j) (by
      dsimp [QSeqSecPartition.toCircuitSecPartition]
      exact (congrArg p.publicOutMask hEqOut).trans hj)
    have hL := congrFun hRt1 (Fin.cast hOutC.symm j)
    have hR := congrFun hRt2 (Fin.cast hOutC.symm j)
    exact hL.symm.trans (hBit.trans hR)

/-- End-to-end `QuartzCec` + `SelfCompBridge` sequential composition (`<= std3`): an elaborated
structural gate-level sequential netlist (`mkElabSeqCircuit nl aig nextLits outLits`) proved
`TraceEquiv` to a constant-time Quartz `QSeqModule` automatically inherits full
`NetlistSeqTraceNonInterference` on `circ` and `TraceNonInterference` under `m`'s
reset discipline. -/
theorem elabNetlist_seqCT_of_quartzCec {In State Out : QType} (m : QSeqModule In State Out)
    (hwf : m.Wf) (hOutNp : Out.hasNoPadding = true) (p : QSeqSecPartition In State Out)
    {gSc : AigerSeq} (hcSc : compileWordToAigSeq (flattenQSeq m) = some gSc)
    (hBound : 2 * scNodeBound (qseqToSeqAig m hwf hcSc p) < 4294967296)
    (hpWfSc : checkCecProbWf (cecProbOfMiter
      (selfCompMiter (qseqToSeqAig m hwf hcSc p))) = true)
    (fuelSc : Nat) (stepsSc : List Cec.FraigStep)
    (hverSc : Cec.verifyCecFraig fuelSc
      (cecProbOfMiter (selfCompMiter (qseqToSeqAig m hwf hcSc p))) stepsSc = true)
    {gCec : AigerSeq} (hcCec : compileWordToAigSeq (flattenQSeq m) = some gCec)
    {nl : ElabNetlist} (hnlWf : checkElabWf nl = true) {aig : Bitblast.Ref.Aig}
    {nextLits outLits : Array UInt32}
    (hlow : lowerElabToAig nl = Except.ok (aig, nextLits, outLits))
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = State.size)
    (hOut : nl.poSigs.size = Out.size) (hOutSz : outLits.size = nl.poSigs.size)
    (hNextSz : nextLits.size = nl.flops.size)
    (hchk : checkMergePairWf gCec.toAig (gCec.outs.toList ++ gCec.latchNext.toList)
      aig (outLits.toList ++ nextLits.toList) = true)
    (fuelCec : Nat) (stepsCec : List Cec.FraigStep)
    (hverCec : Cec.verifyCecFraig fuelCec (mergeMiterProb gCec.toAig
      (gCec.outs.toList ++ gCec.latchNext.toList) aig
      (outLits.toList ++ nextLits.toList)) stepsCec = true) :
    let circ := mkElabSeqCircuit nl aig nextLits outLits
    NetlistSeqTraceNonInterference circ p m hIn hReg hOut ∧
      ∃ hRegTE : (flattenQSeq m).toSeqCircuit.nReg = circ.nReg,
        TraceNonInterference (withQuartzReset m circ hRegTE)
          (p.toCircuitSecPartition (withQuartzReset m circ hRegTE) hIn hReg hOut) := by
  have hQ := qseq_ct_of_fraig m hwf hcSc p hBound hpWfSc fuelSc stepsSc hverSc
  have hCec := quartzSeq_traceEquiv_netlist m hwf hcCec hnlWf hlow hIn hReg hOut hOutSz hNextSz hchk
    fuelCec stepsCec hverCec
  have hRegTE : (flattenQSeq m).toSeqCircuit.nReg =
      (mkElabSeqCircuit nl aig nextLits outLits).nReg := by
    simp [WordModule.toSeqCircuit, mkElabSeqCircuit, hReg]
  have hTr := flatCircuit_seq_traceNI_transfer m p (mkElabSeqCircuit nl aig nextLits outLits)
    hIn hReg hOut rfl rfl hRegTE hCec.2.1 hQ.1 hOutNp
  exact ⟨hTr.2, hRegTE, hTr.1⟩

/-- End-to-end `QuartzCec` + `SelfCompBridge` sequential composition onto a parsed & lowered
structural `NetlistModule` (`lc.toSeqCircuit`, `<= std3`). -/
theorem loweredNetlist_seqCT_of_quartzCec {In State Out : QType} (m : QSeqModule In State Out)
    (hwf : m.Wf) (hOutNp : Out.hasNoPadding = true) (p : QSeqSecPartition In State Out)
    {gSc : AigerSeq} (hcSc : compileWordToAigSeq (flattenQSeq m) = some gSc)
    (hBound : 2 * scNodeBound (qseqToSeqAig m hwf hcSc p) < 4294967296)
    (hpWfSc : checkCecProbWf (cecProbOfMiter
      (selfCompMiter (qseqToSeqAig m hwf hcSc p))) = true)
    (fuelSc : Nat) (stepsSc : List Cec.FraigStep)
    (hverSc : Cec.verifyCecFraig fuelSc
      (cecProbOfMiter (selfCompMiter (qseqToSeqAig m hwf hcSc p))) stepsSc = true)
    {gCec : AigerSeq} (hcCec : compileWordToAigSeq (flattenQSeq m) = some gCec)
    {vmod : NetlistModule} {lib : CellLib} {lc : LoweredCircuit}
    (hlow : lowerNetlist vmod lib = Except.ok lc)
    (hIn : lc.elabNet.piIds.size = In.size) (hReg : lc.elabNet.flops.size = State.size)
    (hOut : lc.elabNet.poSigs.size = Out.size)
    (hOutSz : lc.outLits.size = lc.elabNet.poSigs.size)
    (hNextSz : lc.nextLits.size = lc.elabNet.flops.size)
    (hchk : checkMergePairWf gCec.toAig (gCec.outs.toList ++ gCec.latchNext.toList)
      lc.aig (lc.outLits.toList ++ lc.nextLits.toList) = true)
    (fuelCec : Nat) (stepsCec : List Cec.FraigStep)
    (hverCec : Cec.verifyCecFraig fuelCec (mergeMiterProb gCec.toAig
      (gCec.outs.toList ++ gCec.latchNext.toList) lc.aig
      (lc.outLits.toList ++ lc.nextLits.toList)) stepsCec = true) :
    NetlistSeqTraceNonInterference lc.toSeqCircuit p m hIn hReg hOut ∧
      ∃ hRegTE : (flattenQSeq m).toSeqCircuit.nReg = lc.toSeqCircuit.nReg,
        TraceNonInterference (withQuartzReset m lc.toSeqCircuit hRegTE)
          (p.toCircuitSecPartition (withQuartzReset m lc.toSeqCircuit hRegTE)
            hIn hReg hOut) := by
  have hQ := qseq_ct_of_fraig m hwf hcSc p hBound hpWfSc fuelSc stepsSc hverSc
  have hCec := quartzSeq_traceEquiv_loweredNetlist m hwf hcCec hlow hIn hReg hOut hOutSz hNextSz
    hchk fuelCec stepsCec hverCec
  have hRegTE : (flattenQSeq m).toSeqCircuit.nReg = lc.toSeqCircuit.nReg := by
    simp [WordModule.toSeqCircuit, LoweredCircuit.toSeqCircuit, hReg]
  have hTr := flatCircuit_seq_traceNI_transfer m p lc.toSeqCircuit hIn hReg hOut
    rfl rfl hRegTE hCec.2 hQ.1 hOutNp
  exact ⟨hTr.2, hRegTE, hTr.1⟩

end

end LeanQbe.T.Examples.Quartz.Backend
