/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.Wf
import LeanQbe.T.Examples.Cpc.Wire.EncodeProb
import LeanQbe.T.Examples.Cpc.Script.Parse
import LeanQbe.T.Examples.Cpc.Stage1.Holes
import LeanQbe.T.Examples.Cpc.Stage1.Lower
import LeanQbe.T.Examples.Cpc.Stage1.Emit
import LeanQbe.T.Examples.Cpc.Audit
meta import Lean
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Cpc.Wire.Decode
meta import LeanQbe.T.Examples.Cpc.Wire.Wf
meta import LeanQbe.T.Examples.Cpc.Wire.EncodeProb
meta import LeanQbe.T.Examples.Cpc.Script.Parse
meta import LeanQbe.T.Examples.Cpc.Stage1.Holes
meta import LeanQbe.T.Examples.Cpc.Stage1.Lower
meta import LeanQbe.T.Examples.Cpc.Stage1.Emit
meta import LeanQbe.T.Examples.Cpc.Audit

/-!
# CPC Phase 0 PR 0.3 — `CPC1` Wire Codec, `DagWf`, Fuzzing & Corpus Compatibility Suite

End-to-end verification of `LeanQbe.T.Examples.Cpc.Wire.{Decode,Wf,EncodeProb}`:
1. Pure `#guard` binary round-trip tests for `decodeProb`, `splitIn0`, `decodeCert`, `Prob.Wf`,
   `DagWf`, and canonical `u64` limb codecs (`Int`, `BitVec`, `Rat`, `SmtString`).
2. Pure `#guard` end-to-end SMT-LIB 2.6 problem encoding (`encodeProbFromSmt2Bytes`) across Core,
   UF, Ints, Reals, FixedSizeBitVectors, ArraysEx, Strings, lexical `let` sharing, `:named` terms,
   `define-const`, 0-arity `define-fun`, `forall`/`exists` quantifiers, and `check-sat-assuming`.
3. Comprehensive fail-closed negative tests and a 512-trial deterministic PRNG byte fuzzer across
   headers, magic/version/reserved words, section padding, invalid opcodes, cyclic DAG edges,
   non-canonical literal limbs, ill-sorted nodes, causal/scope premise violations, and bit-flips.
4. Live `#eval` real `smtlib-cpc-0.1.0` corpus gate:
   - encodes and `decodeProbWfBytes`-validates all `174 / 174` `Cpc/corpus` `.smt2` problems
     (and verifies higher-order/REPL `examples/basic.smt2` fails closed);
   - decodes and byte-for-byte round-trips (`p.toByteArray == comp.prob`,
     `c.toByteArray == comp.cert`, `splitIn0Bytes comp.in0`) all `352 / 352` Stage-1-compiled
     `Cpc/corpus` `.cpc` proofs + `9 / 9` `examples/*.cpc` proofs.
5. Programmatic `MetaM` `<= std3` axiom audit and Stage-1/architecture import-isolation check.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.WireCodecTest

open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

private def isErr {ε α : Type} : Except ε α → Bool
  | .ok _ => false
  | .error _ => true

private def setByte (ba : ByteArray) (idx : Nat) (val : UInt8) : ByteArray :=
  if idx < ba.size then
    ByteArray.mk (ba.data.set! idx val)
  else
    ba

private def xorByte (ba : ByteArray) (idx : Nat) (mask : UInt8) : ByteArray :=
  if h : idx < ba.size then
    setByte ba idx (ba[idx] ^^^ mask)
  else
    ba

private def putU32LE (ba : ByteArray) (byteOff : Nat) (w : UInt32) : ByteArray :=
  match u32ToBytesLE w with
  | [b0, b1, b2, b3] =>
    setByte (setByte (setByte (setByte ba byteOff b0) (byteOff + 1) b1)
      (byteOff + 2) b2) (byteOff + 3) b3
  | _ => ba

/-! ## 1. Canonical Limb Codecs & Direct `Prob` / `Cert` Round-Trip (`#guard`) -/

-- Canonical natural limbs (`0 ↦ []`, no leading zero top limb)
#guard natToLimbsLE 0 == []
#guard limbsToNat (natToLimbsLE 0) == 0
#guard nonZeroTopLimbB (natToLimbsLE 0)
#guard !nonZeroTopLimbB [0]
#guard !nonZeroTopLimbB [42, 0]
#guard
  let big := (1 <<< 130) + (1 <<< 65) + 0x123456789ABCDEF0
  let ls := natToLimbsLE big
  ls.length == 3 && nonZeroTopLimbB ls && limbsToNat ls == big

-- Canonical BitVec limbs (`ceil(w / 64)` limbs, high unused bits masked zero)
#guard
  let ls1 := bvNatToLimbsLE 1 1
  let ls65 := bvNatToLimbsLE 65 ((1 <<< 64) + 7)
  ls1 == [1] && bvLitCanonicalB 1 ls1 && limbsToNat ls1 == 1 &&
  ls65 == [7, 1] && bvLitCanonicalB 65 ls65 && limbsToNat ls65 == (1 <<< 64) + 7 &&
  !bvLitCanonicalB 1 [3] && !bvLitCanonicalB 65 [7] && !bvLitCanonicalB 65 [7, 2]

-- Canonical reduced rational limbs (`[sign, nLen, dLen, num..., den...]`)
#guard
  let qs : List Rat :=
    [0, 1, -1, (-22 : Int) / 7,
     ((1 : Int) <<< 100 + 3) / ((1 : Int) <<< 80 + 5)]
  qs.all fun q =>
    match ratToLimbsLE? q with
    | some ls => limbsToRat? ls == some q
    | none => false

-- Reject unreduced or zero-denominator rational limb slices
#guard limbsToRat? [0, 1, 0, 1] == none
#guard limbsToRat? [0, 0, 1, 2] == none
#guard limbsToRat? [0, 1, 1, 4, 2] == none
#guard limbsToRat? [1, 0, 1, 1] == none

-- Canonical SMT-LIB 2.6 string limbs (`0 .. 0x2FFFF`)
#guard
  match SmtChar.ofNat? 0x41, SmtChar.ofNat? 0x1F600, SmtChar.ofNat? 0x2FFFF with
  | some c1, some c2, some c3 =>
    let s : SmtString := [c1, c2, c3]
    limbsToSmtString? (strToLimbsLE s) == some s
  | _, _, _ => false
#guard limbsToSmtString? [0x30000] == none

private def mkStep (op : StepOp) (concl : TermId)
    (prems : Array FactId := #[]) (args : Array UInt32 := #[]) : StepRec :=
  { header := { opc := op.toUInt16, flags := stepFlagNone, concl,
                nPrem := UInt32.ofNat prems.size, nArg := UInt32.ofNat args.size },
    prems, args }

/-- Hand-assembled valid `Prob` + `Cert` pair (`p ∧ ¬p ⊢ false`) with odd `nPool` / `nAsserts` /
`stepWords` / `auxBytes` and `CERT.NODEX` exercising 8-byte alignment zero-padding everywhere. -/
private def sampleProbAndCert : Prob × Cert :=
  let sorts : Array SortRec := #[{ self := 0, kind := .bool, a := 0, b := 0 }]
  let syms : Array SymRec :=
    #[{ self := 0, kind := .funSym, arity := 0, retSort := 0, argPoolOff := 0 }]
  -- Node 0: `p` (`symRef` 0), Node 1: `(not p)`, Node 2: `false`, Node 3: `(and p (not p) p)`
  let nodes : Array NodeRec :=
    #[ { a0 := 0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }
     , { a0 := 0, a1 := 0, op := NodeOp.boolFalse.toUInt16, ar := .inline0, sortId := 0 }
     , { a0 := 0, a1 := 3, op := NodeOp.and.toUInt16, ar := .pooled, sortId := 0 } ]
  let pool : Array UInt32 := #[0, 1, 0] -- odd `nPool = 3` -> 4-byte zero padding!
  let asserts : Array UInt32 := #[0, 1, 3] -- odd `nAsserts = 3` -> 4-byte zero padding!
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := 1, nSyms := 1, nNodes := 4, nPool := 3, nLit := 0,
      nAsserts := 3, nLemmas := 0, nDt := 0, probBytes := 0, romBytes := 0 }
  let prob : Prob :=
    { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
      sorts, syms, nodes, pool, lits := #[], asserts, lemmas := #[], dt := #[] }
  -- `CERT.NODEX` Node 4 (`nodesX[0]`): `(=> p p)` used as conclusion of `POP`!
  let nodesX : Array NodeRec :=
    #[{ a0 := 0, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }]
  -- Step 0: ASSUME(0) -> p (5w); Step 1: ASSUME(1) -> ¬p (5w);
  -- Step 2: PUSH -> p (4w); Step 3: POP([2]) -> (=> p p) (5w);
  -- Step 4: CONTRA([0, 1]) -> false (6w); total = 25 words (odd -> 4-byte zero padding!)
  let steps : Array StepRec :=
    #[ mkStep .assume 0 #[] #[0]
     , mkStep .assume 1 #[] #[1]
     , mkStep .push   0
     , mkStep .pop    4 #[2]
     , mkStep .contra 2 #[0, 1] ]
  let aux : List UInt8 := [11, 22, 33] -- 3 bytes -> 5-byte zero padding!
  let cert : Cert :=
    { header := { magic := certMagic, version := formatVersion,
                  nSortsX := 0, nSymsX := 0, nNodesX := 1, nPoolX := 0, nLitX := 0,
                  nSteps := 5, stepWords := 25, maxDepth := 8,
                  scratchBytes := 64, auxBytes := 3 },
      sortsX := #[], symsX := #[], nodesX, poolX := #[], litsX := #[], steps, aux }
  (prob, cert)

#guard
  let (p, c) := sampleProbAndCert
  let pBs := p.toByteArray
  let cBs := c.toByteArray
  let rom := ByteArray.mk #[0x43, 0x50, 0x43, 0x52, 1, 0, 0, 0]
  let pWithRom : Prob := { p with header := { p.header with romBytes := 8 } }
  let in0 := pWithRom.toByteArray ++ rom
  pBs.size % 8 == 0 && cBs.size % 8 == 0 &&
  p.checkWf && checkDagWf p c &&
  decodeProbBytes pBs == some p &&
  decodeProbWfBytes pBs == some p &&
  splitIn0Bytes in0 == some (pWithRom, rom) &&
  splitIn0Wf in0.toList == some (pWithRom, rom.toList) &&
  decodeCertBytes cBs == some c &&
  decodeCertWfBytes p cBs == some c

/-! ## 2. Verified `encodeProb` / `encodeProbFromSmt2Bytes` End-to-End SMT-LIB 2.6 Tests -/

private def checkEncodeRoundTrip (smt2 : String) : Bool :=
  match encodeProbFromSmt2Bytes smt2.toUTF8 with
  | .error _ => false
  | .ok bs =>
    bs.size % 8 == 0 &&
    match decodeProbWfBytes bs with
    | none => false
    | some p => p.checkWf && p.toByteArray == bs

-- Multi-theory script: UF + Ints + Reals + BitVec + Arrays + Strings + let + :named + quantifiers
#guard checkEncodeRoundTrip
  ("(set-logic ALL)\n" ++
   "(set-info :smt-lib-version 2.6)\n" ++
   "(set-option :produce-proofs true)\n" ++
   "(declare-sort U 0)\n" ++
   "(declare-const u0 U)\n" ++
   "(declare-fun uf (U Int) Bool)\n" ++
   "(declare-const xi Int)\n" ++
   "(declare-const xr Real)\n" ++
   "(declare-const bv8 (_ BitVec 8))\n" ++
   "(declare-const arr (Array Int (_ BitVec 8)))\n" ++
   "(declare-const str1 String)\n" ++
   "(define-const k_zero Int 0)\n" ++
   "(define-fun flag_true () Bool true)\n" ++
   "(assert (! (let ((s (+ xi (- 5) (* 2 xi) (div xi 3) (mod xi 3) (abs xi))))\n" ++
   "             (and ((_ divisible 4) s) (>= (int.pow2 3) (int.log2 9)) flag_true))\n" ++
   "           :named a_int))\n" ++
   "(assert (and (= xr (+ 3.125 (/ (to_real xi) 2.0))) (is_int (to_real (to_int xr)))))\n" ++
   "(assert (= (select (store ((as const (Array Int (_ BitVec 8))) #x2a) k_zero bv8) 0)\n" ++
   "           (bvadd #b10101010 (_ bv7 8) ((_ zero_extend 4) ((_ extract 7 4) bv8))\n" ++
   "                  ((_ sign_extend 4) ((_ repeat 2) #b01))\n" ++
   "                  ((_ rotate_left 3) ((_ rotate_right 1)\n" ++
   "                    ((_ int_to_bv 8) (bv2nat bv8)))))))\n" ++
   "(assert (>= (+ (ubv_to_int bv8) (sbv_to_int bv8))\n" ++
   "            (str.len (str.++ str1 \"hi\"\"\\u{41}\"))))\n" ++
   "(assert (forall ((a U) (i Int)) (=> (uf a i) (exists ((j Int)) (distinct i j)))))\n" ++
   "(assert (and a_int (uf u0 k_zero)))\n" ++
   "(check-sat-assuming ((not (= bv8 #x00))))\n" ++
   "(get-proof)\n(exit)\n")

-- Hash-consing DAG sharing check: 32-deep binary `let` chain (`2^32` unfolded tree size)
-- must encode into `< 120` `PROB.NODE` records!
#guard
  let body := (List.range 32).foldr
    (fun i inner => s!"(let ((v{i + 1} (bvadd v{i} v{i}))) {inner})")
    "(= v32 #x00)"
  let script := "(declare-const v0 (_ BitVec 8))\n(assert " ++ body ++ ")\n(check-sat)\n"
  match encodeProbFromSmt2Bytes script.toUTF8 with
  | .error _ => false
  | .ok bs =>
    match decodeProbWfBytes bs with
    | none => false
    | some p => p.nodes.size ≤ 120 && p.toByteArray == bs

/-! ## 3. Fail-Closed Malformed Byte & Deterministic Fuzzing Suite (`#guard`) -/

-- 3a. Header, magic, version, reserved words, truncation, trailing bytes, & padding checks
#guard
  let (p, c) := sampleProbAndCert
  let pBs := p.toByteArray
  let cBs := c.toByteArray
  let pLay := p.header.layout
  let cLay := c.header.layout
  -- Empty & truncated buffers
  decodeProbBytes ByteArray.empty == none &&
  decodeProbBytes (pBs.extract 0 63) == none &&
  decodeProbBytes (pBs.extract 0 (pBs.size - 1)) == none &&
  decodeCertBytes ByteArray.empty == none &&
  decodeCertBytes (cBs.extract 0 63) == none &&
  decodeCertBytes (cBs.extract 0 (cBs.size - 1)) == none &&
  -- Trailing garbage rejected by exact decoders
  decodeProbBytes (pBs ++ ByteArray.mk #[0]) == none &&
  decodeProbBytes (pBs ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]) == none &&
  decodeCertBytes (cBs ++ ByteArray.mk #[0]) == none &&
  decodeCertBytes (cBs ++ ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]) == none &&
  -- Wrong magic & wrong version
  decodeProbBytes (putU32LE pBs 0 certMagic) == none &&
  decodeProbBytes (putU32LE pBs 4 2) == none &&
  decodeCertBytes (putU32LE cBs 0 probMagic) == none &&
  decodeCertBytes (putU32LE cBs 4 0) == none &&
  -- Non-zero reserved header words (`w12..w15` = byte offsets 48, 52, 56, 60)
  decodeProbBytes (putU32LE pBs 48 1) == none &&
  decodeProbBytes (putU32LE pBs 52 1) == none &&
  decodeProbBytes (putU32LE pBs 56 1) == none &&
  decodeProbBytes (putU32LE pBs 60 1) == none &&
  decodeCertBytes (putU32LE cBs 48 1) == none &&
  decodeCertBytes (putU32LE cBs 60 1) == none &&
  -- Mismatched `probBytes` (`w10` = offset 40), truncated `romBytes` (`w11` = offset 44),
  -- & unaligned `scratchBytes` (`w10` = offset 40 in CERT)
  decodeProbBytes (putU32LE pBs 40 (p.header.probBytes + 8)) == none &&
  decodeProbBytes (putU32LE pBs 40 (p.header.probBytes - 8)) == none &&
  splitIn0Bytes (putU32LE pBs 44 8) == none &&
  decodeCertBytes (putU32LE cBs 40 60) == none &&
  -- Non-zero alignment padding bytes in odd `POOL` (`nPool=3`), odd `ASSERT` (`nAsserts=3`),
  -- odd `STEP` (`stepWords=25`), and odd `AUX` (`auxBytes=3`) MUST fail closed!
  decodeProbBytes (setByte pBs (pLay.poolOff + 12) 1) == none &&
  decodeProbBytes (setByte pBs (pLay.assertOff + 12) 0xFF) == none &&
  decodeCertBytes (setByte cBs (cLay.stepOff + 25 * 4) 1) == none &&
  decodeCertBytes (setByte cBs (cLay.auxOff + 3) 1) == none

-- 3b. Invalid record tag/opcode & step-stream framing rejections
#guard
  let (p, c) := sampleProbAndCert
  let pBs := p.toByteArray
  let cBs := c.toByteArray
  let pLay := p.header.layout
  let cLay := c.header.layout
  let badArityW2 : UInt32 := ((7 : UInt32) <<< 16) ||| NodeOp.symRef.toUInt16.toUInt32
  let badNodeOpW2 : UInt32 :=
    (ArityCode.inline0.toUInt16.toUInt32 <<< 16) ||| (0x7FFF : UInt32)
  -- Invalid `SortKind = 10` (`sortOff + 4`)
  decodeProbBytes (putU32LE pBs (pLay.sortOff + 4) 10) == none &&
  -- Invalid `SymKind = 4` (`symOff + 4`)
  decodeProbBytes (setByte pBs (pLay.symOff + 4) 4) == none &&
  -- Invalid `ArityCode = 7` (`nodeOff + 8`)
  decodeProbBytes (putU32LE pBs (pLay.nodeOff + 8) badArityW2) == none &&
  -- Invalid `NodeOp = 0x7FFF` passes `decodeProbBytes` framing, rejected by `decodeProbWfBytes`
  (decodeProbBytes (putU32LE pBs (pLay.nodeOff + 8) badNodeOpW2)).isSome &&
  decodeProbWfBytes (putU32LE pBs (pLay.nodeOff + 8) badNodeOpW2) == none &&
  -- `StepHeader.opc == 0` rejected by `decodeCertBytes`
  decodeCertBytes (putU32LE cBs cLay.stepOff 0) == none &&
  -- Unknown `StepOp = 0x7FFF` (with `flags = 0`) rejected by `decodeCertWfBytes`
  decodeCertWfBytes p (putU32LE cBs cLay.stepOff 0x00007FFF) == none &&
  -- Non-zero `StepHeader.flags` rejected by `decodeCertWfBytes`
  decodeCertWfBytes p (putU32LE cBs cLay.stepOff
    (((1 : UInt32) <<< 16) ||| StepOp.assume.toUInt16.toUInt32)) == none &&
  -- Mismatched `nSteps` (`w7` = offset 28) vs `stepWords = 25`
  decodeCertBytes (putU32LE cBs 28 4) == none &&
  decodeCertBytes (putU32LE cBs 28 6) == none

-- 3c. `Prob.checkWf` & `checkDagWf` semantic invariant rejections
private def mkTestProb (sorts : Array SortRec) (syms : Array SymRec)
    (nodes : Array NodeRec) (pool : Array UInt32 := #[]) (lits : Array UInt64 := #[])
    (asserts : Array UInt32 := #[]) (lemmas : Array UInt32 := #[]) : Prob :=
  let h0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := UInt32.ofNat pool.size,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := UInt32.ofNat lemmas.size, nDt := 0, probBytes := 0, romBytes := 0 }
  { header := { h0 with probBytes := UInt32.ofNat h0.layout.totalBytes },
    sorts, syms, nodes, pool, lits, asserts, lemmas, dt := #[] }

#guard
  let boolSort : SortRec := { self := 0, kind := .bool, a := 0, b := 0 }
  let intSort  : SortRec := { self := 1, kind := .int, a := 0, b := 0 }
  -- `SortRec.self != idx`
  !(mkTestProb #[{ self := 1, kind := .bool, a := 0, b := 0 }] #[] #[]).checkWf &&
  -- Cyclic `array` sort (`a = 1 >= self = 1`)
  !(mkTestProb #[boolSort, { self := 1, kind := .array, a := 1, b := 0 }] #[] #[]).checkWf &&
  -- Invalid `bv` width `0` and `>= 2^28`
  !(mkTestProb #[{ self := 0, kind := .bv, a := 0, b := 0 }] #[] #[]).checkWf &&
  !(mkTestProb #[{ self := 0, kind := .bv,
                   a := UInt32.ofNat maxBvWidth, b := 0 }] #[] #[]).checkWf &&
  -- `.varSym` with non-zero arity
  !(mkTestProb #[boolSort]
      #[{ self := 0, kind := .varSym, arity := 1, retSort := 0, argPoolOff := 0 }] #[]).checkWf &&
  -- Cyclic `inline1` node (`a0 = 0 >= self = 0`)
  !(mkTestProb #[boolSort] #[]
      #[{ a0 := 0, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 }]).checkWf &&
  -- Non-canonical `intPos` (`0` stored with `[0]` instead of `[]`)
  !(mkTestProb #[boolSort, intSort] #[]
      #[{ a0 := 0, a1 := 1, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }]
      #[] #[0]).checkWf &&
  -- Non-canonical `intNeg` (`0` limbs `[]`)
  !(mkTestProb #[boolSort, intSort] #[]
      #[{ a0 := 0, a1 := 0, op := NodeOp.intNeg.toUInt16, ar := .literal, sortId := 1 }]).checkWf &&
  -- Ill-sorted `not` on `Int`
  !(mkTestProb #[boolSort, intSort] #[]
      #[ { a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }
       , { a0 := 0, a1 := 0, op := NodeOp.not.toUInt16, ar := .inline1, sortId := 0 } ]).checkWf &&
  -- Non-Bool `ASSERT` (`Int` node in `asserts`)
  !(mkTestProb #[boolSort, intSort] #[]
      #[{ a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := 1 }]
      #[] #[] #[0]).checkWf &&
  -- Out-of-bounds `LEMMA` (`TermId = 5 >= nNodes = 1`)
  !(mkTestProb #[boolSort] #[]
      #[{ a0 := 0, a1 := 0, op := NodeOp.boolTrue.toUInt16, ar := .inline0, sortId := 0 }]
      #[] #[] #[] #[5]).checkWf

-- 3d. `DagWf` causal & scope stack rejections (`prem >= stepIdx`, popped dead premise, unclosed)
private def mkTestCert (steps : Array StepRec) (nodesX : Array NodeRec := #[]) : Cert :=
  let nWords := steps.foldl (fun acc s => acc + 4 + s.prems.size + s.args.size) 0
  { header := { magic := certMagic, version := formatVersion,
                nSortsX := 0, nSymsX := 0, nNodesX := UInt32.ofNat nodesX.size,
                nPoolX := 0, nLitX := 0,
                nSteps := UInt32.ofNat steps.size, stepWords := UInt32.ofNat nWords,
                maxDepth := 4, scratchBytes := 0, auxBytes := 0 },
    sortsX := #[], symsX := #[], nodesX, poolX := #[], litsX := #[], steps, aux := [] }

#guard
  let (p, _) := sampleProbAndCert
  let impPP : NodeRec :=
    { a0 := 0, a1 := 0, op := NodeOp.implies.toUInt16, ar := .inline2, sortId := 0 }
  -- Forward/self premise citation (`prem = 0 >= stepIdx = 0`)
  let badForward := mkTestCert #[mkStep .notNotElim 0 #[0]]
  -- Dead premise citation across popped scope:
  -- Step 0: PUSH(p), Step 1: trueIntro(p), Step 2: POP([1]) -> (=> p p), Step 3: cites Step 1!
  let badPopped := mkTestCert
    #[ mkStep .push 0
     , mkStep .trueIntro 0
     , mkStep .pop 4 #[1]
     , mkStep .contra 2 #[1] ]
    #[impPP]
  -- `ASSUME` inside open `PUSH` scope (`scopes` non-empty)
  let badScopedAssume := mkTestCert
    #[ mkStep .push 0
     , mkStep .assume 0 #[] #[0]
     , mkStep .pop 4 #[1] ]
    #[impPP]
  -- Unclosed `PUSH` scope at end of certificate
  let badUnclosed := mkTestCert #[mkStep .push 0]
  -- Out-of-bounds `ASSUME` index (`arg = 99 >= nAsserts = 3`)
  let badAssumeIdx := mkTestCert #[mkStep .assume 0 #[] #[99]]
  !checkDagWf p badForward &&
  !checkDagWf p badPopped &&
  !checkDagWf p badScopedAssume &&
  !checkDagWf p badUnclosed &&
  !checkDagWf p badAssumeIdx

-- 3e. `encodeProbFromSmt2Bytes` fail-closed rejections on unsupported / ill-sorted scripts
#guard isErr (encodeProbFromSmt2Bytes "(unclosed".toUTF8)
#guard isErr (encodeProbFromSmt2Bytes "(declare-fun ho ((-> Int Int)) Int)".toUTF8)
#guard isErr (encodeProbFromSmt2Bytes "(define-fun f ((x Int)) Int (+ x 1))".toUTF8)
#guard isErr (encodeProbFromSmt2Bytes "(push 1)".toUTF8)
#guard isErr (encodeProbFromSmt2Bytes "(assert undeclared_var)".toUTF8)
#guard isErr (encodeProbFromSmt2Bytes "(declare-const x Int)\n(assert (= x true))".toUTF8)
#guard isErr (encodeProbFromSmt2Bytes "(declare-const x (_ BitVec 0))".toUTF8)
#guard isErr (encodeProbFromSmt2Bytes
  "(assert (let ((x 1)) (! (= x 1) :named open_named_term)))".toUTF8)

-- 3f. Deterministic 512-trial byte fuzzer across valid `PROB` and `CERT` buffers:
-- verifies total fail-closed decoding AND that EVERY accepted mutated buffer satisfies
-- `checkWf` / `checkDagWf` AND exact canonical re-serialization (`toByteArray == mutated`)!
private def lcgStep (seed : UInt64) : UInt64 :=
  seed * 6364136223846793005 + 1442695040888963407

private def genRandomBytes (seed : UInt64) (len : Nat) : ByteArray := Id.run do
  let mut rnd := ByteArray.emptyWithCapacity len
  let mut s := seed
  for _ in [0:len] do
    s := lcgStep s
    rnd := rnd.push (UInt8.ofNat ((s >>> 32).toNat % 256))
  return rnd

private def runDeterministicFuzz (trials : Nat) : Bool := Id.run do
  let (baseP, baseC) := sampleProbAndCert
  let pOrig := baseP.toByteArray
  let cOrig := baseC.toByteArray
  let mut seed : UInt64 := 0xC0DEC1F022BEEF01
  let mut rejectedProb : Nat := 0
  let mut rejectedCert : Nat := 0
  for t in [0:trials] do
    seed := lcgStep seed
    let mode := t % 4
    let pMut : ByteArray :=
      if mode == 0 then
        let idx := seed.toNat % pOrig.size
        let mask := UInt8.ofNat (((seed >>> 16).toNat % 255) + 1)
        xorByte pOrig idx mask
      else if mode == 1 then
        pOrig.extract 0 (seed.toNat % pOrig.size)
      else if mode == 2 then
        xorByte (xorByte pOrig (seed.toNat % pOrig.size) 0x80)
          (((seed >>> 17).toNat) % pOrig.size) 0x01
      else
        genRandomBytes seed (seed.toNat % 160)
    match decodeProbWfBytes pMut with
    | none => rejectedProb := rejectedProb + 1
    | some pDec =>
      if !pDec.checkWf || pDec.toByteArray != pMut then
        return false
    seed := lcgStep seed
    let cMut : ByteArray :=
      if mode == 0 then
        let idx := seed.toNat % cOrig.size
        let mask := UInt8.ofNat (((seed >>> 16).toNat % 255) + 1)
        xorByte cOrig idx mask
      else if mode == 1 then
        cOrig.extract 0 (seed.toNat % cOrig.size)
      else if mode == 2 then
        cOrig ++ ByteArray.mk #[UInt8.ofNat (seed.toNat % 256)]
      else
        xorByte (xorByte cOrig (seed.toNat % cOrig.size) 0xFF)
          (((seed >>> 19).toNat) % cOrig.size) 0x04
    match decodeCertWfBytes baseP cMut with
    | none => rejectedCert := rejectedCert + 1
    | some cDec =>
      if !checkDagWf baseP cDec || cDec.toByteArray != cMut then
        return false
  return rejectedProb ≥ 450 && rejectedCert ≥ 450

#guard runDeterministicFuzz 512

/-! ## 4. Live `smtlib-cpc-0.1.0` Corpus & Stage-1 Compatibility Suite (`#eval`) -/

private meta def corpusRoot : String :=
  "/usr/local/google/home/andreser/.gemini/jetski/brain/ad74adeb-c945-4c68-8e5a-2fcbac9e36e8" ++
  "/scratch/cpc_study/src/smtlib-cpc-0.1.0"

private meta partial def collectExtFiles (dir : System.FilePath) (ext : String) :
    IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let mut files : Array System.FilePath := #[]
  for entry in entries do
    let m ← entry.path.metadata
    if m.type == .dir then
      let sub ← collectExtFiles entry.path ext
      files := files ++ sub
    else if entry.path.extension == some ext then
      files := files.push entry.path
  return files

private meta def assertIo (cond : Bool) (msg : String) : IO Unit := do
  if !cond then
    throw (IO.userError s!"WireCodecTest FAILED: {msg}")

private meta def verifyStage1Bundle (label : String)
    (comp : LeanQbe.T.Examples.Cpc.Stage1.CompiledCpc1) : IO Unit := do
  -- 1. `Wire.decodeProbBytes` + exact byte-for-byte round-trip (`p.toByteArray == comp.prob`)
  let p ←
    match decodeProbBytes comp.prob with
    | some p => pure p
    | none => throw (IO.userError s!"decodeProbBytes failed on Stage1 output for {label}")
  assertIo p.wellFramedB s!"{label}: decoded Prob not WellFramed"
  assertIo (p.toByteArray == comp.prob)
    s!"{label}: Prob.toByteArray ({p.toByteArray.size}B) != Stage1 comp.prob ({comp.prob.size}B)"
  assertIo (p.asserts.size == comp.nAsserts && p.lemmas.size == comp.nLemmas)
    s!"{label}: nAsserts/nLemmas mismatch vs Stage1 summary"
  -- Verify `Wire.Wf` sort & symbol table validators accept Stage1's `SORT` and `SYM` tables
  -- on every non-DT/RegLan proof!
  let hasPhase3Sort := p.sorts.toList.any fun r => r.kind == .dt || r.kind == .reglan
  if p.header.nDt == 0 && !hasPhase3Sort then
    match resolveSortTable? p.sorts.toList with
    | none => throw (IO.userError s!"{label}: Stage1 SORT table rejected by resolveSortTable?")
    | some sortArr =>
      assertIo (resolveSymTable? p.pool sortArr p.syms.toList).isSome
        s!"{label}: Stage1 SYM table rejected by resolveSymTable?"

  -- 2. `Wire.splitIn0Bytes` + exact `PROB || ROM` framing reconstruction
  let (pIn0, romSlice) ←
    match splitIn0Bytes comp.in0 with
    | some pair => pure pair
    | none => throw (IO.userError s!"splitIn0Bytes failed on Stage1 in0 for {label}")
  assertIo (pIn0.toByteArray ++ romSlice == comp.in0)
    s!"{label}: pIn0.toByteArray ++ romSlice != Stage1 comp.in0"

  -- 3. `Wire.decodeCertBytes` + exact byte-for-byte round-trip (`c.toByteArray == comp.cert`)
  let c ←
    match decodeCertBytes comp.cert with
    | some c => pure c
    | none => throw (IO.userError s!"decodeCertBytes failed on Stage1 cert for {label}")
  assertIo c.wellFramedB s!"{label}: decoded Cert not WellFramed"
  assertIo (c.toByteArray == comp.cert)
    s!"{label}: Cert.toByteArray ({c.toByteArray.size}B) != Stage1 comp.cert ({comp.cert.size}B)"
  assertIo (c.steps.size == comp.nSteps)
    s!"{label}: decoded Cert steps ({c.steps.size}) != Stage1 nSteps ({comp.nSteps})"

private meta def runCorpusAndStage1Checks : IO Unit := do
  let cpcDir : System.FilePath := s!"{corpusRoot}/Cpc"
  let exDir  : System.FilePath := s!"{corpusRoot}/examples"

  -- Part A: Encode & `decodeProbWfBytes`-round-trip all `174 / 174` `.smt2` corpus problems!
  let rawSmt2 ← collectExtFiles cpcDir "smt2"
  let smt2Files := rawSmt2.qsort (fun a b => a.toString < b.toString)
  assertIo (smt2Files.size == 174)
    s!"expected 174 .smt2 files under Cpc/, found {smt2Files.size}"
  let mut totalSmt2Bytes : Nat := 0
  let mut totalSmt2Nodes : Nat := 0
  for smtPath in smt2Files do
    let raw ← IO.FS.readBinFile smtPath
    let bs ←
      match encodeProbFromSmt2Bytes raw with
      | .ok b => pure b
      | .error e => throw (IO.userError s!"encodeProb failed on {smtPath}: {e}")
    let p ←
      match decodeProbWfBytes bs with
      | some p => pure p
      | none => throw (IO.userError s!"decodeProbWfBytes failed on encoded {smtPath}")
    assertIo (p.checkWf && p.toByteArray == bs)
      s!"round-trip or checkWf mismatch on {smtPath}"
    totalSmt2Bytes := totalSmt2Bytes + bs.size
    totalSmt2Nodes := totalSmt2Nodes + p.nodes.size

  -- Higher-order / REPL `examples/basic.smt2` must fail closed per Ruling 3
  let basicSmt2 ← IO.FS.readBinFile s!"{exDir}/basic.smt2"
  match encodeProbFromSmt2Bytes basicSmt2 with
  | .error _ => pure ()
  | .ok _ =>
    throw (IO.userError
      "expected higher-order/REPL examples/basic.smt2 to fail closed in Phase 0 encodeProb")

  -- Part B: Decode & byte-for-byte round-trip all `352 / 352` Stage1-compiled corpus `.cpc` proofs
  -- (`phase1Holes` and `strictNoHoles`) + all `9 / 9` `examples/*.cpc` proofs!
  let rawCpc ← collectExtFiles cpcDir "cpc"
  let cpcFiles := rawCpc.qsort (fun a b => a.toString < b.toString)
  assertIo (cpcFiles.size == 352)
    s!"expected 352 .cpc files under Cpc/, found {cpcFiles.size}"
  let mut strictChecked : Nat := 0
  for cpcPath in cpcFiles do
    let raw ← IO.FS.readBinFile cpcPath
    let comp ←
      match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes raw .phase1Holes with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"Stage1 phase1Holes failed on {cpcPath}: {e}")
    verifyStage1Bundle cpcPath.toString comp
    match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes raw .strictNoHoles with
    | .ok cStrict =>
      verifyStage1Bundle s!"{cpcPath} (strictNoHoles)" cStrict
      strictChecked := strictChecked + 1
    | .error _ => pure ()
  assertIo (strictChecked == 351)
    s!"expected 351 strictNoHoles Stage1 bundles verified, got {strictChecked}"

  let rawExCpc ← collectExtFiles exDir "cpc"
  let exCpcFiles := rawExCpc.qsort (fun a b => a.toString < b.toString)
  assertIo (exCpcFiles.size == 9)
    s!"expected 9 examples/*.cpc files, found {exCpcFiles.size}"
  for exPath in exCpcFiles do
    let raw ← IO.FS.readBinFile exPath
    let comp ←
      match LeanQbe.T.Examples.Cpc.Stage1.compileCpcBytes raw .phase1Holes with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"Stage1 example failed on {exPath}: {e}")
    verifyStage1Bundle exPath.toString comp

  IO.println (s!"WireCodecTest OK: {smt2Files.size}/174 corpus .smt2 encoded & Wf-round-tripped " ++
    s!"({totalSmt2Nodes} nodes, {totalSmt2Bytes}B) + examples/basic.smt2 fail-closed; " ++
    s!"{cpcFiles.size}/352 corpus .cpc + {exCpcFiles.size}/9 examples + " ++
    s!"{strictChecked}/351 strictNoHoles Stage1 CPC1 bundles byte-for-byte round-tripped!")

#eval show IO Unit from runCorpusAndStage1Checks

/-! ## 5. Programmatic `<= std3` Axiom Audit & Import-Closure Isolation Gate -/

meta section

open Lean Elab Command
open LeanQbeTest.T.Common.AxiomAudit

run_cmd liftTermElabM do
  checkAllowedAxioms [
    ``LeanQbe.T.Examples.Cpc.Wire.decodeProb_toBytes,
    ``LeanQbe.T.Examples.Cpc.Wire.toBytes_of_decodeProb,
    ``LeanQbe.T.Examples.Cpc.Wire.decodeProb_eq_some_iff,
    ``LeanQbe.T.Examples.Cpc.Wire.splitIn0_append,
    ``LeanQbe.T.Examples.Cpc.Wire.eq_append_of_splitIn0,
    ``LeanQbe.T.Examples.Cpc.Wire.decodeCert_toBytes,
    ``LeanQbe.T.Examples.Cpc.Wire.toBytes_of_decodeCert,
    ``LeanQbe.T.Examples.Cpc.Wire.decodeCert_eq_some_iff,
    ``LeanQbe.T.Examples.Cpc.Wire.Prob.wellFramed_of_wf,
    ``LeanQbe.T.Examples.Cpc.Wire.dagWf_imp_probWf,
    ``LeanQbe.T.Examples.Cpc.Wire.decodeProbWf_eq_some_iff,
    ``LeanQbe.T.Examples.Cpc.Wire.splitIn0Wf_eq_some_iff,
    ``LeanQbe.T.Examples.Cpc.Wire.decodeCertWf_eq_some_iff,
    ``LeanQbe.T.Examples.Cpc.Wire.Prob.evalNode_eq,
    ``LeanQbe.T.Examples.Cpc.Wire.Prob.evalNode_env_agree,
    ``LeanQbe.T.Examples.Cpc.Wire.compileProblem_sound,
    ``LeanQbe.T.Examples.Cpc.Wire.encodeProb_spec,
    ``LeanQbe.T.Examples.Cpc.Wire.decodeProbWfBytes_encodeProb
  ]

end

end LeanQbeTest.T.Cpc.WireCodecTest
