/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Sem
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Program
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Separation-Logic Contracts for `LIA1` Cutsat Checker (`GrindCheckers.Cutsat.Spec`)

Defines:
- Mode 0 (`i64`/`i128` fast path) memory decoders (`acc128Val`, `decodeFastFact`,
  `decodeFastFacts`, `decodeFastFrame`, `decodeFastBStack`, `FastMetaInv`) and `Spec`s for all
  `11` functions in `liaFast_fns`.
- Mode 1 (`LcnfC0BigNum`) memory decoders (`decodeSbnAt`, `sbnSlotWf`, `accBnVal`,
  `decodeBnFact`, `decodeBnFacts`, `decodeBnFrame`, `decodeBnBStack`, `BnMetaInv`) and `Spec`s
  for all `15` functions in `liaBn_fns`.
- Unified `liaEnv : Env` mapping all `36` functions of `liaModule` (`10` reused `bn_*` specs +
  `11` Mode 0 specs + `15` Mode 1 / entry specs).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open Int.Internal.Linear (Context)

/-! ## 1. Mode 0 (`i64`/`i128`) Memory Decoders & Invariants -/

/-- Unsigned 128-bit positive accumulator at slot `s` of `acc`. -/
@[expose] public def acc128Pos (as : List (BitVec 64)) (s : Nat) : Nat :=
  (as.getD (4 * s) 0#64).toNat + 2 ^ 64 * (as.getD (4 * s + 1) 0#64).toNat

/-- Unsigned 128-bit negative accumulator at slot `s` of `acc`. -/
@[expose] public def acc128Neg (as : List (BitVec 64)) (s : Nat) : Nat :=
  (as.getD (4 * s + 2) 0#64).toNat + 2 ^ 64 * (as.getD (4 * s + 3) 0#64).toNat

/-- Signed integer value represented by the 4-word signed-magnitude `u128` accumulator at slot
`s`. -/
@[expose] public def acc128Val (as : List (BitVec 64)) (s : Nat) : Int :=
  Int.ofNat (acc128Pos as s) - Int.ofNat (acc128Neg as s)

/-- Decode Mode 0 fact `idx` from flat `facts` word array (`stride = nVars + 3`). -/
@[expose] public def decodeFastFact (fs : List (BitVec 64)) (nVars stride idx : Nat) : Fact :=
  let base := idx * stride
  { kind := (fs.getD base 0#64).toNat
    div := Int.ofNat (fs.getD (base + 1) 0#64).toNat
    const := (fs.getD (base + 2) 0#64).toInt
    coeffs := (List.range nVars).map fun v => (fs.getD (base + 3 + v) 0#64).toInt }

/-- Decode all `maxFacts` Mode 0 fact slots. -/
@[expose] public def decodeFastFacts (fs : List (BitVec 64))
    (nVars stride maxFacts : Nat) : List Fact :=
  (List.range maxFacts).map (decodeFastFact fs nVars stride)

/-- Decode Mode 0 branch frame `j` from flat `bstack` word array (`bstride = stride + 1`). -/
@[expose] public def decodeFastFrame (bs : List (BitVec 64))
    (nVars stride j : Nat) : BranchFrame :=
  let bbase := j * (stride + 1)
  { savedN := (bs.getD bbase 0#64).toNat
    rhs :=
      { kind := (bs.getD (bbase + 1) 0#64).toNat
        div := Int.ofNat (bs.getD (bbase + 2) 0#64).toNat
        const := (bs.getD (bbase + 3) 0#64).toInt
        coeffs := (List.range nVars).map fun v => (bs.getD (bbase + 4 + v) 0#64).toInt } }

/-- Decode all `maxDepth` Mode 0 branch stack frames. -/
@[expose] public def decodeFastBStack (bs : List (BitVec 64))
    (nVars stride maxDepth : Nat) : List BranchFrame :=
  (List.range maxDepth).map (decodeFastFrame bs nVars stride)

/-- Structural invariant on the 8-word Mode 0 `meta` array and buffer dimensions. -/
@[expose] public def FastMetaInv (ms fs bs as : List (BitVec 64)) : Prop :=
  ms.length = 8 ∧
  let nVars := (ms.getD 0 0#64).toNat
  let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat
  let stride := (ms.getD 5 0#64).toNat
  nVars ≤ 65536 ∧ maxFacts ≤ 65536 ∧ maxDepth ≤ 4096 ∧
  1 ≤ maxFacts ∧ 1 ≤ maxDepth ∧
  nFacts ≤ maxFacts ∧ sp ≤ maxDepth ∧
  stride = nVars + 3 ∧
  fs.length = maxFacts * stride ∧
  bs.length = maxDepth * (stride + 1) ∧
  as.length = 4 * (nVars + 1) + 4

/-- Static Mode 0 configuration words in `meta` (`nVars, maxFacts, maxDepth, stride`) stay fixed
across step calls. -/
@[expose] public def FastMetaSameCfg (ms ms' : List (BitVec 64)) : Prop :=
  ms'.length = 8 ∧
  ms'.getD 0 0#64 = ms.getD 0 0#64 ∧
  ms'.getD 2 0#64 = ms.getD 2 0#64 ∧
  ms'.getD 4 0#64 = ms.getD 4 0#64 ∧
  ms'.getD 5 0#64 = ms.getD 5 0#64

/-- Combined semantic invariant for Mode 0 state under `ctx`. -/
@[expose] public def FastSemInv (ctx : Context) (ms fs bs : List (BitVec 64)) : Prop :=
  let nVars := (ms.getD 0 0#64).toNat
  let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat
  let stride := (ms.getD 5 0#64).toNat
  let F := decodeFastFacts fs nVars stride maxFacts
  let B := decodeFastBStack bs nVars stride maxDepth
  BStackWf nFacts B sp ∧ StackInv ctx F nFacts B sp

/-! ## 2. Mode 0 Function Contracts (`Spec`) -/

@[expose] public def liaAcc128MulAddSpec : Spec [i64, i64, i64] [i64] :=
  fun (acc, w, a, ()) m Q _ =>
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧
      (array64 acc as ⋆ R) m ∧
      ∀ (ret : BitVec 64) (as' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        as'.length = 4 →
        (array64 acc as' ⋆ R) m' →
        (ret = 1#64 → acc128Val as' 0 = acc128Val as 0 + w.toInt * a.toInt) →
        Q (ret, ()) m'

@[expose] public def liaAcc128FinishSpec : Spec [i64, i64] [i64] :=
  fun (acc, outP, ()) m Q _ =>
    ∃ (as : List (BitVec 64)) (v0 : BitVec 64) (R : Mem 64 → Prop),
      as.length = 4 ∧
      (array64 acc as ⋆ cell64 outP v0 ⋆ R) m ∧
      ∀ (ret : BitVec 64) (v' : BitVec 64) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        (array64 acc as ⋆ cell64 outP v' ⋆ R) m' →
        (ret = 1#64 → v'.toInt = acc128Val as 0) →
        Q (ret, ()) m'

@[expose] public def liaAcc128FinishModSpec : Spec [i64, i64, i64] [i64] :=
  fun (acc, d, outP, ()) m Q _ =>
    ∃ (as : List (BitVec 64)) (v0 : BitVec 64) (R : Mem 64 → Prop),
      as.length = 4 ∧
      (array64 acc as ⋆ cell64 outP v0 ⋆ R) m ∧
      ∀ (ret : BitVec 64) (v' : BitVec 64) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        (array64 acc as ⋆ cell64 outP v' ⋆ R) m' →
        (ret = 1#64 →
          0 < d.toNat ∧ d.toNat < 2 ^ 63 ∧
          v'.toInt = (acc128Val as 0).emod (Int.ofNat d.toNat) ∧
          v'.toNat < d.toNat) →
        Q (ret, ()) m'

@[expose] public def liaLoadProbFastSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (prob, pwords, mPtr, facts, ()) m Q _ =>
    ∃ (ps ms fs : List (BitVec 64)) (R : Mem 64 → Prop),
      pwords.toNat = ps.length ∧
      2 ≤ ps.length ∧ ps.length < 2 ^ 58 ∧
      (ps.getD 0 0#64).toNat % 2 ^ 32 = LIA_PROB_MAGIC ∧
      (ps.getD 0 0#64).toNat / 2 ^ 32 = (ms.getD 0 0#64).toNat ∧
      (ps.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat ∧
      ms.length = 8 ∧
      (ms.getD 0 0#64).toNat ≤ 65536 ∧
      (ms.getD 1 0#64).toNat ≤ (ms.getD 2 0#64).toNat ∧
      (ms.getD 2 0#64).toNat ≤ 65536 ∧
      (ms.getD 5 0#64).toNat = (ms.getD 0 0#64).toNat + 3 ∧
      fs.length = (ms.getD 2 0#64).toNat * (ms.getD 5 0#64).toNat ∧
      (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (fs' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        fs'.length = fs.length →
        (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ R) m' →
        (ret = 1#64 →
          ∃ hyps, parseProbW ps = some ((ms.getD 0 0#64).toNat, hyps) ∧
            hyps.length = (ms.getD 1 0#64).toNat ∧
            ∀ (ctx : Context), (∀ h ∈ hyps, h.holds ctx) →
              ∀ i, i < (ms.getD 1 0#64).toNat →
                (decodeFastFact fs' (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat i).holds ctx) →
        Q (ret, ()) m'

@[expose] public def liaStepFastAccSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cert, cwords, mPtr, facts, acc, ()) m Q _ =>
    ∃ (cs ms fs as : List (BitVec 64)) (R : Mem 64 → Prop),
      cwords.toNat = cs.length ∧ cs.length < 2 ^ 58 ∧
      ms.length = 8 ∧
      let nVars := (ms.getD 0 0#64).toNat
      let nFacts := (ms.getD 1 0#64).toNat
      let maxFacts := (ms.getD 2 0#64).toNat
      let stride := (ms.getD 5 0#64).toNat
      nVars ≤ 65536 ∧ maxFacts ≤ 65536 ∧ 1 ≤ maxFacts ∧
      nFacts ≤ maxFacts ∧ stride = nVars + 3 ∧
      fs.length = maxFacts * stride ∧
      as.length = 4 * (nVars + 1) + 4 ∧
      (ms.getD 6 0#64).toNat ≤ cs.length ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ms' fs' as' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        ms'.length = 8 → fs'.length = fs.length → as'.length = as.length →
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
        (ret = 1#64 →
          FastMetaSameCfg ms ms' ∧
          ms'.getD 3 0#64 = ms.getD 3 0#64 ∧
          (ms'.getD 1 0#64).toNat = nFacts + 1 ∧
          nFacts + 1 ≤ maxFacts ∧
          (ms.getD 6 0#64).toNat ≤ (ms'.getD 6 0#64).toNat ∧
          (ms'.getD 6 0#64).toNat ≤ cs.length ∧
          (∀ i, i < nFacts →
            decodeFastFact fs' nVars stride i = decodeFastFact fs nVars stride i) ∧
          ∀ (ctx : Context),
            (∀ i, i < nFacts → (decodeFastFact fs nVars stride i).holds ctx) →
            (decodeFastFact fs' nVars stride nFacts).holds ctx) →
        Q (ret, ()) m'

@[expose] public def liaCeilDivFastSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (cert, cwords, mPtr, facts, ()) m Q _ =>
    ∃ (cs ms fs : List (BitVec 64)) (R : Mem 64 → Prop),
      cwords.toNat = cs.length ∧ cs.length < 2 ^ 58 ∧
      ms.length = 8 ∧
      let nVars := (ms.getD 0 0#64).toNat
      let nFacts := (ms.getD 1 0#64).toNat
      let maxFacts := (ms.getD 2 0#64).toNat
      let stride := (ms.getD 5 0#64).toNat
      nVars ≤ 65536 ∧ maxFacts ≤ 65536 ∧ 1 ≤ maxFacts ∧
      nFacts ≤ maxFacts ∧ stride = nVars + 3 ∧
      fs.length = maxFacts * stride ∧
      (ms.getD 6 0#64).toNat ≤ cs.length ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ms' fs' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        ms'.length = 8 → fs'.length = fs.length →
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ R) m' →
        (ret = 1#64 →
          FastMetaSameCfg ms ms' ∧
          ms'.getD 3 0#64 = ms.getD 3 0#64 ∧
          (ms'.getD 1 0#64).toNat = nFacts + 1 ∧
          nFacts + 1 ≤ maxFacts ∧
          (ms.getD 6 0#64).toNat ≤ (ms'.getD 6 0#64).toNat ∧
          (ms'.getD 6 0#64).toNat ≤ cs.length ∧
          (∀ i, i < nFacts →
            decodeFastFact fs' nVars stride i = decodeFastFact fs nVars stride i) ∧
          ∀ (ctx : Context),
            (∀ i, i < nFacts → (decodeFastFact fs nVars stride i).holds ctx) →
            (decodeFastFact fs' nVars stride nFacts).holds ctx) →
        Q (ret, ()) m'

@[expose] public def liaBranchFastSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cert, cwords, mPtr, facts, bstack, ()) m Q _ =>
    ∃ (cs ms fs bs : List (BitVec 64)) (R : Mem 64 → Prop),
      cwords.toNat = cs.length ∧ cs.length < 2 ^ 58 ∧
      ms.length = 8 ∧
      let nVars := (ms.getD 0 0#64).toNat
      let nFacts := (ms.getD 1 0#64).toNat
      let maxFacts := (ms.getD 2 0#64).toNat
      let sp := (ms.getD 3 0#64).toNat
      let maxDepth := (ms.getD 4 0#64).toNat
      let stride := (ms.getD 5 0#64).toNat
      nVars ≤ 65536 ∧ maxFacts ≤ 65536 ∧ maxDepth ≤ 4096 ∧
      1 ≤ maxFacts ∧ 1 ≤ maxDepth ∧
      nFacts ≤ maxFacts ∧ sp ≤ maxDepth ∧ stride = nVars + 3 ∧
      fs.length = maxFacts * stride ∧
      bs.length = maxDepth * (stride + 1) ∧
      (ms.getD 6 0#64).toNat ≤ cs.length ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ms' fs' bs' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        ms'.length = 8 → fs'.length = fs.length → bs'.length = bs.length →
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs' ⋆ R) m' →
        (ret = 1#64 →
          FastMetaSameCfg ms ms' ∧
          (ms'.getD 1 0#64).toNat = nFacts + 1 ∧
          nFacts + 1 ≤ maxFacts ∧
          (ms'.getD 3 0#64).toNat = sp + 1 ∧
          sp + 1 ≤ maxDepth ∧
          (ms.getD 6 0#64).toNat ≤ (ms'.getD 6 0#64).toNat ∧
          (ms'.getD 6 0#64).toNat ≤ cs.length ∧
          ((∀ j, j < sp → (bs.getD (j * (stride + 1)) 0#64).toNat < maxFacts) →
            ∀ j, j < sp + 1 → (bs'.getD (j * (stride + 1)) 0#64).toNat < maxFacts) ∧
          ∀ (ctx : Context), FastSemInv ctx ms fs bs → FastSemInv ctx ms' fs' bs') →
        Q (ret, ()) m'

@[expose] public def liaUnsatFastSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cert, cwords, mPtr, facts, bstack, ()) m Q _ =>
    ∃ (cs ms fs bs : List (BitVec 64)) (R : Mem 64 → Prop),
      cwords.toNat = cs.length ∧ cs.length < 2 ^ 58 ∧
      ms.length = 8 ∧
      let nVars := (ms.getD 0 0#64).toNat
      let nFacts := (ms.getD 1 0#64).toNat
      let maxFacts := (ms.getD 2 0#64).toNat
      let sp := (ms.getD 3 0#64).toNat
      let maxDepth := (ms.getD 4 0#64).toNat
      let stride := (ms.getD 5 0#64).toNat
      nVars ≤ 65536 ∧ maxFacts ≤ 65536 ∧ maxDepth ≤ 4096 ∧
      1 ≤ maxFacts ∧ 1 ≤ maxDepth ∧
      nFacts ≤ maxFacts ∧ sp ≤ maxDepth ∧ stride = nVars + 3 ∧
      fs.length = maxFacts * stride ∧
      bs.length = maxDepth * (stride + 1) ∧
      (ms.getD 6 0#64).toNat ≤ cs.length ∧
      (∀ j, j < sp → (bs.getD (j * (stride + 1)) 0#64).toNat < maxFacts) ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ms' fs' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64 ∨ ret = 2#64) →
        ms'.length = 8 → fs'.length = fs.length →
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs ⋆ R) m' →
        (ret = 1#64 →
          FastMetaSameCfg ms ms' ∧
          (ms'.getD 1 0#64).toNat ≤ maxFacts ∧
          (ms'.getD 3 0#64).toNat + 1 = sp ∧
          (ms.getD 6 0#64).toNat ≤ (ms'.getD 6 0#64).toNat ∧
          (ms'.getD 6 0#64).toNat ≤ cs.length ∧
          ∀ (ctx : Context), FastSemInv ctx ms fs bs → FastSemInv ctx ms' fs' bs) →
        (ret = 2#64 → ∀ (ctx : Context), FastSemInv ctx ms fs bs → False) →
        Q (ret, ()) m'

@[expose] public def liaCheckWordsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prob, pwords, cert, cwords, work, wwords, ()) m Q _ =>
    ∃ (ps cs ws : List (BitVec 64)) (R : Mem 64 → Prop),
      pwords.toNat = ps.length ∧ cwords.toNat = cs.length ∧ wwords.toNat = ws.length ∧
      ps.length < 2 ^ 58 ∧ cs.length < 2 ^ 58 ∧ ws.length < 2 ^ 58 ∧
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ws' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        ws'.length = ws.length →
        (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) m' →
        (ret = 1#64 →
          ∃ nVars hyps, parseProbW ps = some (nVars, hyps) ∧
            ∀ (ctx : Context), ¬ (∀ h ∈ hyps, h.holds ctx)) →
        Q (ret, ()) m'

/-! ## 3. Mode 1 (`LcnfC0BigNum`) Memory Decoders & Invariants -/

/-- Signed arbitrary-precision integer value of a Mode 1 slot at word offset `off`:
`[neg, len, limbs[0..len-1]]`. -/
@[expose] public def decodeSbnAt (ws : List (BitVec 64)) (off : Nat) : Int :=
  let neg := (ws.getD off 0#64).toNat
  let len := (ws.getD (off + 1) 0#64).toNat
  let mag := limbsVal ((ws.drop (off + 2)).take len)
  if neg = 0 then Int.ofNat mag else -Int.ofNat mag

/-- Well-formedness (trimmed canonical signed-magnitude representation) of a Mode 1 slot. -/
@[expose] public def sbnSlotWf (ws : List (BitVec 64)) (off maxLimbs : Nat) : Prop :=
  off + 2 + maxLimbs ≤ ws.length ∧
  let neg := (ws.getD off 0#64).toNat
  let len := (ws.getD (off + 1) 0#64).toNat
  (neg = 0 ∨ neg = 1) ∧
  len ≤ maxLimbs ∧
  (len = 0 → neg = 0) ∧
  (0 < len → ws.getD (off + 2 + len - 1) 0#64 ≠ 0#64)

/-- Signed integer value of a Mode 1 `(pos, neg)` accumulator at word offset `off` with limb
capacity `cap`. -/
@[expose] public def accBnVal (as : List (BitVec 64)) (off cap : Nat) : Int :=
  let pn := (as.getD off 0#64).toNat
  let nn := (as.getD (off + cap + 1) 0#64).toNat
  Int.ofNat (limbsVal ((as.drop (off + 1)).take pn)) -
    Int.ofNat (limbsVal ((as.drop (off + cap + 2)).take nn))

/-- Capacity invariant on a Mode 1 `(pos, neg)` accumulator at word offset `off`. -/
@[expose] public def accBnWf (as : List (BitVec 64)) (off cap : Nat) : Prop :=
  off + 2 * (cap + 1) ≤ as.length ∧
  (as.getD off 0#64).toNat ≤ cap ∧
  (as.getD (off + cap + 1) 0#64).toNat ≤ cap

/-- Decode Mode 1 fact `idx` from flat `facts` word array (`ss = maxLimbs + 2`,
`fs = 1 + (nVars + 2) * ss`). -/
@[expose] public def decodeBnFact (fs : List (BitVec 64)) (nVars ss fstr idx : Nat) : Fact :=
  let base := idx * fstr
  { kind := (fs.getD base 0#64).toNat
    div := decodeSbnAt fs (base + 1)
    const := decodeSbnAt fs (base + 1 + ss)
    coeffs := (List.range nVars).map fun v => decodeSbnAt fs (base + 1 + (2 + v) * ss) }

/-- All `nVars + 2` BigNum slots in Mode 1 fact `idx` are well-formed (trimmed, `≤ maxLimbs`). -/
@[expose] public def bnFactSlotsWf (fs : List (BitVec 64))
    (nVars maxLimbs ss fstr idx : Nat) : Prop :=
  ∀ k, k < nVars + 2 → sbnSlotWf fs (idx * fstr + 1 + k * ss) maxLimbs

/-- Decode all `maxFacts` Mode 1 facts. -/
@[expose] public def decodeBnFacts (fs : List (BitVec 64))
    (nVars ss fstr maxFacts : Nat) : List Fact :=
  (List.range maxFacts).map (decodeBnFact fs nVars ss fstr)

/-- Decode Mode 1 branch frame `j` from `bstack` (`bstride = fstr + 1`). -/
@[expose] public def decodeBnFrame (bs : List (BitVec 64))
    (nVars ss fstr j : Nat) : BranchFrame :=
  let bbase := j * (fstr + 1)
  { savedN := (bs.getD bbase 0#64).toNat
    rhs :=
      { kind := (bs.getD (bbase + 1) 0#64).toNat
        div := decodeSbnAt bs (bbase + 2)
        const := decodeSbnAt bs (bbase + 2 + ss)
        coeffs := (List.range nVars).map fun v => decodeSbnAt bs (bbase + 2 + (2 + v) * ss) } }

/-- All `nVars + 2` BigNum slots in Mode 1 branch frame `j` are well-formed. -/
@[expose] public def bnFrameSlotsWf (bs : List (BitVec 64))
    (nVars maxLimbs ss fstr j : Nat) : Prop :=
  ∀ k, k < nVars + 2 → sbnSlotWf bs (j * (fstr + 1) + 2 + k * ss) maxLimbs

/-- Decode all `maxDepth` Mode 1 branch frames. -/
@[expose] public def decodeBnBStack (bs : List (BitVec 64))
    (nVars ss fstr maxDepth : Nat) : List BranchFrame :=
  (List.range maxDepth).map (decodeBnFrame bs nVars ss fstr)

/-- Static Mode 1 configuration fields in `meta` (`16` words). -/
@[expose] public def BnMetaCfg (ms : List (BitVec 64)) : Prop :=
  ms.length = 16 ∧
  let nVars := (ms.getD 0 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat
  let maxLimbs := (ms.getD 5 0#64).toNat
  let ss := (ms.getD 6 0#64).toNat
  let fstr := (ms.getD 7 0#64).toNat
  let cap := (ms.getD 8 0#64).toNat
  let astr := (ms.getD 9 0#64).toNat
  1 ≤ maxLimbs ∧ maxLimbs ≤ 64 ∧
  nVars ≤ 4096 ∧ maxFacts ≤ 4096 ∧ maxDepth ≤ 256 ∧
  1 ≤ maxFacts ∧ 1 ≤ maxDepth ∧
  ss = maxLimbs + 2 ∧
  fstr = 1 + (nVars + 2) * ss ∧
  cap = 2 * maxLimbs + 2 ∧
  astr = 2 * (cap + 1)

/-- Static Mode 1 config words in `meta` remain unchanged across step calls. -/
@[expose] public def BnMetaSameCfg (ms ms' : List (BitVec 64)) : Prop :=
  ms'.length = 16 ∧
  ms'.getD 0 0#64 = ms.getD 0 0#64 ∧
  ms'.getD 2 0#64 = ms.getD 2 0#64 ∧
  ms'.getD 4 0#64 = ms.getD 4 0#64 ∧
  ms'.getD 5 0#64 = ms.getD 5 0#64 ∧
  ms'.getD 6 0#64 = ms.getD 6 0#64 ∧
  ms'.getD 7 0#64 = ms.getD 7 0#64 ∧
  ms'.getD 8 0#64 = ms.getD 8 0#64 ∧
  ms'.getD 9 0#64 = ms.getD 9 0#64

/-- Combined semantic + slot-well-formedness invariant for Mode 1 state under `ctx`. -/
@[expose] public def BnSemInv (ctx : Context) (ms fs bs : List (BitVec 64)) : Prop :=
  let nVars := (ms.getD 0 0#64).toNat
  let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat
  let maxLimbs := (ms.getD 5 0#64).toNat
  let ss := (ms.getD 6 0#64).toNat
  let fstr := (ms.getD 7 0#64).toNat
  let F := decodeBnFacts fs nVars ss fstr maxFacts
  let B := decodeBnBStack bs nVars ss fstr maxDepth
  (∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i) ∧
  (∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j) ∧
  BStackWf nFacts B sp ∧
  StackInv ctx F nFacts B sp

/-! ## 4. Mode 1 Function Contracts (`Spec`) -/

@[expose] public def sbnReadSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cert, cwords, mPtr, out, maxLimbs, ()) m Q _ =>
    ∃ (cs ms os : List (BitVec 64)) (R : Mem 64 → Prop),
      cwords.toNat = cs.length ∧ cs.length < 2 ^ 58 ∧
      ms.length = 16 ∧
      (ms.getD 10 0#64).toNat ≤ cs.length ∧
      1 ≤ maxLimbs.toNat ∧ maxLimbs.toNat ≤ 64 ∧
      maxLimbs.toNat + 2 ≤ os.length ∧ os.length < 2 ^ 58 ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 out os ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ms' os' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        ms'.length = 16 → os'.length = os.length →
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 out os' ⋆ R) m' →
        (ret = 1#64 →
          (∀ k, k < 16 → k ≠ 10 → ms'.getD k 0#64 = ms.getD k 0#64) ∧
          (ms.getD 10 0#64).toNat < (ms'.getD 10 0#64).toNat ∧
          (ms'.getD 10 0#64).toNat ≤ cs.length ∧
          sbnSlotWf os' 0 maxLimbs.toNat) →
        Q (ret, ()) m'

@[expose] public def sbnFromI64Spec : Spec [i64, i64] [i64] :=
  fun (out, x, ()) m Q _ =>
    ∃ (os : List (BitVec 64)) (maxLimbs : Nat) (R : Mem 64 → Prop),
      1 ≤ maxLimbs ∧ maxLimbs ≤ 64 ∧
      maxLimbs + 2 ≤ os.length ∧ os.length < 2 ^ 58 ∧
      (array64 out os ⋆ R) m ∧
      ∀ (ret : BitVec 64) (os' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        os'.length = os.length →
        (array64 out os' ⋆ R) m' →
        (ret = 1#64 → sbnSlotWf os' 0 maxLimbs ∧ decodeSbnAt os' 0 = x.toInt) →
        Q (ret, ()) m'

@[expose] public def sbnAddSignedSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (a, b, out, tmp0, maxLimbs, ()) m Q _ =>
    ∃ (aXs bXs oXs tXs : List (BitVec 64)) (R : Mem 64 → Prop),
      1 ≤ maxLimbs.toNat ∧ maxLimbs.toNat ≤ 64 ∧
      sbnSlotWf aXs 0 maxLimbs.toNat ∧ sbnSlotWf bXs 0 maxLimbs.toNat ∧
      maxLimbs.toNat + 2 ≤ oXs.length ∧ maxLimbs.toNat + 1 ≤ tXs.length ∧
      aXs.length < 2 ^ 58 ∧ bXs.length < 2 ^ 58 ∧ oXs.length < 2 ^ 58 ∧ tXs.length < 2 ^ 58 ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs ⋆ array64 tmp0 tXs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (oXs' tXs' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        oXs'.length = oXs.length → tXs'.length = tXs.length →
        (array64 a aXs ⋆ array64 b bXs ⋆ array64 out oXs' ⋆ array64 tmp0 tXs' ⋆ R) m' →
        (ret = 1#64 →
          sbnSlotWf oXs' 0 maxLimbs.toNat ∧
          decodeSbnAt oXs' 0 = decodeSbnAt aXs 0 + decodeSbnAt bXs 0) →
        Q (ret, ()) m'

@[expose] public def sbnMulAccSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (acc, wSlot, aSlot, tmp0, tmp1, cap, ()) m Q _ =>
    ∃ (accXs wXs aXs t0Xs t1Xs : List (BitVec 64)) (maxLimbs : Nat) (R : Mem 64 → Prop),
      1 ≤ maxLimbs ∧ maxLimbs ≤ 64 ∧ cap.toNat = 2 * maxLimbs + 2 ∧
      accBnWf accXs 0 cap.toNat ∧
      sbnSlotWf wXs 0 maxLimbs ∧ sbnSlotWf aXs 0 maxLimbs ∧
      cap.toNat + 2 ≤ t0Xs.length ∧ cap.toNat + 2 ≤ t1Xs.length ∧
      accXs.length < 2 ^ 58 ∧ wXs.length < 2 ^ 58 ∧ aXs.length < 2 ^ 58 ∧
      t0Xs.length < 2 ^ 58 ∧ t1Xs.length < 2 ^ 58 ∧
      (array64 acc accXs ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
        array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (accXs' t0Xs' t1Xs' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        accXs'.length = accXs.length → t0Xs'.length = t0Xs.length → t1Xs'.length = t1Xs.length →
        (array64 acc accXs' ⋆ array64 wSlot wXs ⋆ array64 aSlot aXs ⋆
          array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m' →
        (ret = 1#64 →
          accBnWf accXs' 0 cap.toNat ∧
          accBnVal accXs' 0 cap.toNat =
            accBnVal accXs 0 cap.toNat + decodeSbnAt wXs 0 * decodeSbnAt aXs 0) →
        Q (ret, ()) m'

@[expose] public def sbnFinishSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (acc, out, tmp0, cap, maxLimbs, ()) m Q _ =>
    ∃ (accXs oXs t0Xs : List (BitVec 64)) (R : Mem 64 → Prop),
      1 ≤ maxLimbs.toNat ∧ maxLimbs.toNat ≤ 64 ∧ cap.toNat = 2 * maxLimbs.toNat + 2 ∧
      accBnWf accXs 0 cap.toNat ∧
      maxLimbs.toNat + 2 ≤ oXs.length ∧ cap.toNat + 2 ≤ t0Xs.length ∧
      accXs.length < 2 ^ 58 ∧ oXs.length < 2 ^ 58 ∧ t0Xs.length < 2 ^ 58 ∧
      (array64 acc accXs ⋆ array64 out oXs ⋆ array64 tmp0 t0Xs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (oXs' t0Xs' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        oXs'.length = oXs.length → t0Xs'.length = t0Xs.length →
        (array64 acc accXs ⋆ array64 out oXs' ⋆ array64 tmp0 t0Xs' ⋆ R) m' →
        (ret = 1#64 →
          sbnSlotWf oXs' 0 maxLimbs.toNat ∧
          decodeSbnAt oXs' 0 = accBnVal accXs 0 cap.toNat) →
        Q (ret, ()) m'

@[expose] public def sbnFinishModSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (acc, dSlot, out, tmp0, tmp1, cap, ()) m Q _ =>
    ∃ (accXs dXs oXs t0Xs t1Xs : List (BitVec 64)) (maxLimbs : Nat) (R : Mem 64 → Prop),
      1 ≤ maxLimbs ∧ maxLimbs ≤ 64 ∧ cap.toNat = 2 * maxLimbs + 2 ∧
      accBnWf accXs 0 cap.toNat ∧
      sbnSlotWf dXs 0 maxLimbs ∧
      maxLimbs + 2 ≤ oXs.length ∧ cap.toNat + 2 ≤ t0Xs.length ∧ cap.toNat + 2 ≤ t1Xs.length ∧
      accXs.length < 2 ^ 58 ∧ dXs.length < 2 ^ 58 ∧ oXs.length < 2 ^ 58 ∧
      t0Xs.length < 2 ^ 58 ∧ t1Xs.length < 2 ^ 58 ∧
      (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out oXs ⋆
        array64 tmp0 t0Xs ⋆ array64 tmp1 t1Xs ⋆ R) m ∧
      ∀ (ret : BitVec 64) (oXs' t0Xs' t1Xs' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        oXs'.length = oXs.length → t0Xs'.length = t0Xs.length → t1Xs'.length = t1Xs.length →
        (array64 acc accXs ⋆ array64 dSlot dXs ⋆ array64 out oXs' ⋆
          array64 tmp0 t0Xs' ⋆ array64 tmp1 t1Xs' ⋆ R) m' →
        (ret = 1#64 →
          0 < decodeSbnAt dXs 0 ∧
          sbnSlotWf oXs' 0 maxLimbs ∧
          decodeSbnAt oXs' 0 = (accBnVal accXs 0 cap.toNat).emod (decodeSbnAt dXs 0)) →
        Q (ret, ()) m'

@[expose] public def liaLoadProbBnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (prob, pwords, mPtr, facts, tmp, ()) m Q _ =>
    ∃ (ps ms fs ts : List (BitVec 64)) (R : Mem 64 → Prop),
      pwords.toNat = ps.length ∧ 2 ≤ ps.length ∧ ps.length < 2 ^ 58 ∧
      (ps.getD 0 0#64).toNat % 2 ^ 32 = LIA_PROB_MAGIC ∧
      (ps.getD 0 0#64).toNat / 2 ^ 32 = (ms.getD 0 0#64).toNat ∧
      (ps.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat ∧
      BnMetaCfg ms ∧
      (ms.getD 1 0#64).toNat ≤ (ms.getD 2 0#64).toNat ∧
      fs.length = (ms.getD 2 0#64).toNat * (ms.getD 7 0#64).toNat ∧
      ts.length = 6 * ((ms.getD 8 0#64).toNat + 2) ∧
      (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 tmp ts ⋆ R) m ∧
      ∀ (ret : BitVec 64) (fs' ts' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        fs'.length = fs.length → ts'.length = ts.length →
        (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 tmp ts' ⋆ R) m' →
        (ret = 1#64 →
          ∃ hyps, parseProbW ps = some ((ms.getD 0 0#64).toNat, hyps) ∧
            hyps.length = (ms.getD 1 0#64).toNat ∧
            (∀ i, i < (ms.getD 1 0#64).toNat →
              bnFactSlotsWf fs' (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat
                (ms.getD 6 0#64).toNat (ms.getD 7 0#64).toNat i) ∧
            ∀ (ctx : Context), (∀ h ∈ hyps, h.holds ctx) →
              ∀ i, i < (ms.getD 1 0#64).toNat →
                (decodeBnFact fs' (ms.getD 0 0#64).toNat (ms.getD 6 0#64).toNat
                  (ms.getD 7 0#64).toNat i).holds ctx) →
        Q (ret, ()) m'

@[expose] public def liaStepBnAccSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cert, cwords, mPtr, facts, acc, tmp, ()) m Q _ =>
    ∃ (cs ms fs as ts : List (BitVec 64)) (R : Mem 64 → Prop),
      cwords.toNat = cs.length ∧ cs.length < 2 ^ 58 ∧
      BnMetaCfg ms ∧
      let nVars := (ms.getD 0 0#64).toNat
      let nFacts := (ms.getD 1 0#64).toNat
      let maxFacts := (ms.getD 2 0#64).toNat
      let maxLimbs := (ms.getD 5 0#64).toNat
      let ss := (ms.getD 6 0#64).toNat
      let fstr := (ms.getD 7 0#64).toNat
      let cap := (ms.getD 8 0#64).toNat
      let astr := (ms.getD 9 0#64).toNat
      nFacts ≤ maxFacts ∧ (ms.getD 10 0#64).toNat ≤ cs.length ∧
      fs.length = maxFacts * fstr ∧
      as.length = (nVars + 1) * astr ∧
      ts.length = 6 * (cap + 2) ∧
      (∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i) ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆
        array64 acc as ⋆ array64 tmp ts ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ms' fs' as' ts' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        ms'.length = 16 → fs'.length = fs.length → as'.length = as.length → ts'.length = ts.length →
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
          array64 acc as' ⋆ array64 tmp ts' ⋆ R) m' →
        (ret = 1#64 →
          BnMetaSameCfg ms ms' ∧
          ms'.getD 3 0#64 = ms.getD 3 0#64 ∧
          (ms'.getD 1 0#64).toNat = nFacts + 1 ∧
          nFacts + 1 ≤ maxFacts ∧
          (ms.getD 10 0#64).toNat ≤ (ms'.getD 10 0#64).toNat ∧
          (ms'.getD 10 0#64).toNat ≤ cs.length ∧
          (∀ i, i < nFacts →
            decodeBnFact fs' nVars ss fstr i = decodeBnFact fs nVars ss fstr i) ∧
          (∀ i, i < nFacts + 1 → bnFactSlotsWf fs' nVars maxLimbs ss fstr i) ∧
          ∀ (ctx : Context),
            (∀ i, i < nFacts → (decodeBnFact fs nVars ss fstr i).holds ctx) →
            (decodeBnFact fs' nVars ss fstr nFacts).holds ctx) →
        Q (ret, ()) m'

@[expose] public def liaCeilDivBnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cert, cwords, mPtr, facts, tmp, ()) m Q _ =>
    ∃ (cs ms fs ts : List (BitVec 64)) (R : Mem 64 → Prop),
      cwords.toNat = cs.length ∧ cs.length < 2 ^ 58 ∧
      BnMetaCfg ms ∧
      let nVars := (ms.getD 0 0#64).toNat
      let nFacts := (ms.getD 1 0#64).toNat
      let maxFacts := (ms.getD 2 0#64).toNat
      let maxLimbs := (ms.getD 5 0#64).toNat
      let ss := (ms.getD 6 0#64).toNat
      let fstr := (ms.getD 7 0#64).toNat
      let cap := (ms.getD 8 0#64).toNat
      nFacts ≤ maxFacts ∧ (ms.getD 10 0#64).toNat ≤ cs.length ∧
      fs.length = maxFacts * fstr ∧
      ts.length = 6 * (cap + 2) ∧
      (∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i) ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆ array64 tmp ts ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ms' fs' ts' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        ms'.length = 16 → fs'.length = fs.length → ts'.length = ts.length →
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp ts' ⋆ R) m' →
        (ret = 1#64 →
          BnMetaSameCfg ms ms' ∧
          ms'.getD 3 0#64 = ms.getD 3 0#64 ∧
          (ms'.getD 1 0#64).toNat = nFacts + 1 ∧
          nFacts + 1 ≤ maxFacts ∧
          (ms.getD 10 0#64).toNat ≤ (ms'.getD 10 0#64).toNat ∧
          (ms'.getD 10 0#64).toNat ≤ cs.length ∧
          (∀ i, i < nFacts →
            decodeBnFact fs' nVars ss fstr i = decodeBnFact fs nVars ss fstr i) ∧
          (∀ i, i < nFacts + 1 → bnFactSlotsWf fs' nVars maxLimbs ss fstr i) ∧
          ∀ (ctx : Context),
            (∀ i, i < nFacts → (decodeBnFact fs nVars ss fstr i).holds ctx) →
            (decodeBnFact fs' nVars ss fstr nFacts).holds ctx) →
        Q (ret, ()) m'

/-- Branch-stack `savedN` bounds & strict monotonicity across active frames `0 .. sp - 1`. -/
@[expose] public def BnBStackBounds (bs : List (BitVec 64)) (fstr nFacts sp : Nat) : Prop :=
  (∀ j, j < sp → (bs.getD (j * (fstr + 1)) 0#64).toNat < nFacts) ∧
  (∀ j k, j < k → k < sp →
    (bs.getD (j * (fstr + 1)) 0#64).toNat < (bs.getD (k * (fstr + 1)) 0#64).toNat)

@[expose] public def liaBranchBnSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cert, cwords, mPtr, facts, bstack, tmp, ()) m Q _ =>
    ∃ (cs ms fs bs ts : List (BitVec 64)) (R : Mem 64 → Prop),
      cwords.toNat = cs.length ∧ cs.length < 2 ^ 58 ∧
      BnMetaCfg ms ∧
      let nVars := (ms.getD 0 0#64).toNat
      let nFacts := (ms.getD 1 0#64).toNat
      let maxFacts := (ms.getD 2 0#64).toNat
      let sp := (ms.getD 3 0#64).toNat
      let maxDepth := (ms.getD 4 0#64).toNat
      let maxLimbs := (ms.getD 5 0#64).toNat
      let ss := (ms.getD 6 0#64).toNat
      let fstr := (ms.getD 7 0#64).toNat
      let cap := (ms.getD 8 0#64).toNat
      nFacts ≤ maxFacts ∧ sp ≤ maxDepth ∧ (ms.getD 10 0#64).toNat ≤ cs.length ∧
      fs.length = maxFacts * fstr ∧
      bs.length = maxDepth * (fstr + 1) ∧
      ts.length = 6 * (cap + 2) ∧
      (∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i) ∧
      (∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j) ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆
        array64 bstack bs ⋆ array64 tmp ts ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ms' fs' bs' ts' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        ms'.length = 16 → fs'.length = fs.length → bs'.length = bs.length → ts'.length = ts.length →
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
          array64 bstack bs' ⋆ array64 tmp ts' ⋆ R) m' →
        (ret = 1#64 →
          BnMetaSameCfg ms ms' ∧
          (ms'.getD 1 0#64).toNat = nFacts + 1 ∧
          nFacts + 1 ≤ maxFacts ∧
          (ms'.getD 3 0#64).toNat = sp + 1 ∧
          sp + 1 ≤ maxDepth ∧
          (ms.getD 10 0#64).toNat ≤ (ms'.getD 10 0#64).toNat ∧
          (ms'.getD 10 0#64).toNat ≤ cs.length ∧
          (∀ i, i < nFacts + 1 → bnFactSlotsWf fs' nVars maxLimbs ss fstr i) ∧
          (∀ j, j < sp + 1 → bnFrameSlotsWf bs' nVars maxLimbs ss fstr j) ∧
          (BnBStackBounds bs fstr nFacts sp → BnBStackBounds bs' fstr (nFacts + 1) (sp + 1)) ∧
          ∀ (ctx : Context), BnSemInv ctx ms fs bs → BnSemInv ctx ms' fs' bs') →
        Q (ret, ()) m'

@[expose] public def liaUnsatBnSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (cert, cwords, mPtr, facts, bstack, tmp, ()) m Q _ =>
    ∃ (cs ms fs bs ts : List (BitVec 64)) (R : Mem 64 → Prop),
      cwords.toNat = cs.length ∧ cs.length < 2 ^ 58 ∧
      BnMetaCfg ms ∧
      let nVars := (ms.getD 0 0#64).toNat
      let nFacts := (ms.getD 1 0#64).toNat
      let maxFacts := (ms.getD 2 0#64).toNat
      let sp := (ms.getD 3 0#64).toNat
      let maxDepth := (ms.getD 4 0#64).toNat
      let maxLimbs := (ms.getD 5 0#64).toNat
      let ss := (ms.getD 6 0#64).toNat
      let fstr := (ms.getD 7 0#64).toNat
      let cap := (ms.getD 8 0#64).toNat
      nFacts ≤ maxFacts ∧ sp ≤ maxDepth ∧ (ms.getD 10 0#64).toNat ≤ cs.length ∧
      fs.length = maxFacts * fstr ∧
      bs.length = maxDepth * (fstr + 1) ∧
      ts.length = 6 * (cap + 2) ∧
      (∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i) ∧
      (∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j) ∧
      BnBStackBounds bs fstr nFacts sp ∧
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆
        array64 bstack bs ⋆ array64 tmp ts ⋆ R) m ∧
      ∀ (ret : BitVec 64) (ms' fs' ts' : List (BitVec 64)) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64 ∨ ret = 2#64) →
        ms'.length = 16 → fs'.length = fs.length → ts'.length = ts.length →
        (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
          array64 bstack bs ⋆ array64 tmp ts' ⋆ R) m' →
        (ret = 1#64 →
          BnMetaSameCfg ms ms' ∧
          (ms'.getD 1 0#64).toNat ≤ maxFacts ∧
          (ms'.getD 3 0#64).toNat + 1 = sp ∧
          (ms.getD 10 0#64).toNat ≤ (ms'.getD 10 0#64).toNat ∧
          (ms'.getD 10 0#64).toNat ≤ cs.length ∧
          (∀ i, i < (ms'.getD 1 0#64).toNat → bnFactSlotsWf fs' nVars maxLimbs ss fstr i) ∧
          BnBStackBounds bs fstr (ms'.getD 1 0#64).toNat (ms'.getD 3 0#64).toNat ∧
          ∀ (ctx : Context), BnSemInv ctx ms fs bs → BnSemInv ctx ms' fs' bs) →
        (ret = 2#64 → ∀ (ctx : Context), BnSemInv ctx ms fs bs → False) →
        Q (ret, ()) m'

/-- Top-level byte-buffer contract for `lia_check_bytes(prob, plen, cert, clen, work, wlen)`. -/
@[expose] public def liaCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prob, plen, cert, clen, work, wlen, ()) m Q _ =>
    ∃ (pb cb : List UInt8) (R : Mem 64 → Prop),
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wlen.toNat < 2 ^ 60 ∧
      (bytes prob pb ⋆ bytes cert cb ⋆ region work wlen.toNat ⋆ R) m ∧
      ∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 1#64) →
        (bytes prob pb ⋆ bytes cert cb ⋆ region work wlen.toNat ⋆ R) m' →
        (ret = 1#64 →
          ∃ ws nVars hyps, bytes64 ws = pb ∧ parseProbW ws = some (nVars, hyps) ∧
            ∀ (ctx : Context), ¬ (∀ h ∈ hyps, h.holds ctx)) →
        Q (ret, ()) m'

/-! ## 5. Unified Verification Environment (`liaEnv`) -/

/-- Canonical environment assigning contracts to all `36` functions of `liaModule`. -/
@[expose] public def liaEnv : Env
  | "bn_trim", [.bits 64, .bits 64], [.bits 64] => bnTrimSpec
  | "bn_copy", [.bits 64, .bits 64, .bits 64], [] => bnCopySpec
  | "bn_zero", [.bits 64, .bits 64], [] => bnZeroSpec
  | "bn_cmp_fixed", [.bits 64, .bits 64, .bits 64], [.bits 64] => bnCmpFixedSpec
  | "bn_cmp", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnCmpSpec
  | "bn_add", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnAddSpec
  | "bn_add_one", [.bits 64, .bits 64, .bits 64], [.bits 64] => bnAddOneSpec
  | "bn_sub", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnSubSpec
  | "bn_mul", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => bnMulSpec
  | "bn_divmod", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] => bnDivModSpec
  | "lia_acc128_mul_add", [.bits 64, .bits 64, .bits 64], [.bits 64] => liaAcc128MulAddSpec
  | "lia_acc128_finish", [.bits 64, .bits 64], [.bits 64] => liaAcc128FinishSpec
  | "lia_acc128_finish_mod", [.bits 64, .bits 64, .bits 64], [.bits 64] => liaAcc128FinishModSpec
  | "lia_load_prob_fast", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaLoadProbFastSpec
  | "lia_farkas_fast", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaStepFastAccSpec
  | "lia_ceildiv_fast", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => liaCeilDivFastSpec
  | "lia_dvdcomb_fast", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaStepFastAccSpec
  | "lia_dvdtight_fast", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaStepFastAccSpec
  | "lia_branch_fast", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaBranchFastSpec
  | "lia_unsat_fast", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaUnsatFastSpec
  | "lia_check_fast", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaCheckWordsSpec
  | "sbn_read", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sbnReadSpec
  | "sbn_from_i64", [.bits 64, .bits 64], [.bits 64] => sbnFromI64Spec
  | "sbn_add_signed", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    sbnAddSignedSpec
  | "sbn_mul_acc", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    sbnMulAccSpec
  | "sbn_finish", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sbnFinishSpec
  | "sbn_finish_mod", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    sbnFinishModSpec
  | "lia_load_prob_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaLoadProbBnSpec
  | "lia_farkas_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaStepBnAccSpec
  | "lia_ceildiv_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaCeilDivBnSpec
  | "lia_dvdcomb_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaStepBnAccSpec
  | "lia_dvdtight_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaStepBnAccSpec
  | "lia_branch_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaBranchBnSpec
  | "lia_unsat_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaUnsatBnSpec
  | "lia_check_bn", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaCheckWordsSpec
  | "lia_check_bytes", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    liaCheckBytesSpec
  | _, _, _ => fun _ _ _ _ => False

end LeanQbe.T.Examples.GrindCheckers.Cutsat
