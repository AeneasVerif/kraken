/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.Legal
import LeanQbe.T.PrintC
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Sundance.Src.Header
import LeanQbe.T.Examples.Sundance.Src.Arena
import LeanQbe.T.Examples.Sundance.Src.Parser
import LeanQbe.T.Examples.Sundance.Src.Cnf
import LeanQbeTest.T.Common.StrUtil
meta import Lean.Elab.Command
meta import LeanQbe.T.Legal
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Decode
meta import LeanQbe.T.Examples.Sundance.Src.Header
meta import LeanQbe.T.Examples.Sundance.Src.Arena
meta import LeanQbe.T.Examples.Sundance.Src.Parser
meta import LeanQbe.T.Examples.Sundance.Src.Cnf
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Common.StrUtil

/-!
# Sundance Phase-1 `P1-1` Frontend End-to-End Verification (`SundanceFrontendTest`)

M6 leaf test (private imports only, `0` X64/Arm64 imports) verifying the complete `C0++` Sundance
Phase-1 frontend (`Header`, `Arena`, `Parser`, `Cnf`, linked with `C0Alloc` `PageBuddy`):
1. Architecture-isolation guard (`0` X64/Arm64 imports).
2. Structural & ABI guards: closed acyclic module (`0` externs, `0` exits), unique names, `<= 6`
   arguments per function, multi-target IL legality (`aarch64`, `scalar64`, `x64*`), and `PrintC`
   C99 & header emission.
3. Strict `<= std3` axiom audit (`0` sorry, `0` unsafe) on all `*_wf` theorems.
4. `PrintC` C99 + `gcc -std=c99 -O2 -fsanitize=address,undefined -fno-sanitize-recover=all`
   stress test in `/tmp` parsing real SMT-LIB2 formulas (Bool/Tseitin/`let`, UF/`define-fun`/
   `distinct`, LRA/LIA mixed Int/Real, NIA nonlinearity, BitVec, mono+parametric Datatypes,
   Quantifiers with `:pattern`, trivial UNSAT, zero-copy `CPC1` `PROB` roundtrip, and adversarial
   fail-closed inputs) AND verifying exact `PROB`/`CERT` wire headers (`Cpc.Wire.Format`).
5. Bit-exact verified `InterpVM` (`interpFlatCallBA` over `ArenaMem` `ByteArray`s, lockstep-proved
   against `FlatInterp` / `Func.wp`) parity (`rc`, `FrontendSummary`, `PROB`, `CERT`, and `DIMACS`
   bytes 100% bit-for-bit identical to native ASan+UBSan output across every fixture!).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceFrontendTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Src.Header
open LeanQbe.T.Examples.Sundance.Src.Arena
open LeanQbe.T.Examples.Sundance.Src.Parser
open LeanQbe.T.Examples.Sundance.Src.Cnf

-- 1. Architecture-isolation guard: frontend tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceFrontendTest leaked arch imports: {arch.toList}"

-- 2. Structural, ABI, Multi-Target IL Legality & PrintC Guards
#guard sundanceFrontendMod.fns.length ≥ 60
#guard (sundanceFrontendMod.fns.map Fn.name).eraseDups.length == sundanceFrontendMod.fns.length
#guard sundanceFrontendMod.checkAcyclic == true
#guard sundanceFrontendMod.externs.isEmpty
#guard sundanceFrontendMod.exits.isEmpty
#guard sundanceFrontendMod.fns.all fun f => f.as.length ≤ 6
#guard [LegalTarget.aarch64, .scalar64, .x64, .x64SSE, .x64AVX2, .x64AVX512].all fun t =>
  sundanceFrontendMod.fns.all fun f => f.body.isLegal t
#guard (PrintC.ppTModule sundanceFrontendMod).isOk
#guard
  match PrintC.ppTHeader sundanceFrontendMod with
  | .ok hdr =>
    (hdr.splitOn "sundance_frontend_bytes(").length > 1 &&
    (hdr.splitOn "sundance_frontend_query_bytes(").length > 1
  | .error _ => false

/-! ## 3. Strict `<= std3` Axiom Audit -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``sd_header_fns_wf
    , ``sd_arena_fns_wf
    , ``sd_parser_fns_wf
    , ``sd_cnf_fns_wf
    , ``sundanceFrontendMod_wf
    ]

/-! ## 4. Wire Helpers & Representative SMT-LIB2 / CPC1 Test Fixtures -/

private def readU32LE (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 |||
  ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) |||
  ((b.get! (off + 3)).toUInt32 <<< 24)

private structure SummaryView where
  status : UInt32
  errCode : UInt32
  nSorts : UInt32
  nSyms : UInt32
  nNodes : UInt32
  nAsserts : UInt32
  nDtWords : UInt32
  nVars : UInt32
  nClauses : UInt32
  nCnfSteps : UInt32
  theoryMask : UInt32
  isLinear : UInt32
  probOff : UInt32
  probLen : UInt32
  certOff : UInt32
  certLen : UInt32
  dimacsOff : UInt32
  dimacsLen : UInt32
  nNodesX : UInt32
  unsatTrivial : UInt32
  logicId : UInt32
  unsupFlags : UInt32
  nPatterns : UInt32
  nNamed : UInt32
  nCheckSats : UInt32
  annotOff : UInt32
  deriving BEq, Repr

private def decodeSummary (out : ByteArray) : SummaryView :=
  { status := readU32LE out 0,       errCode := readU32LE out 4,
    nSorts := readU32LE out 8,       nSyms := readU32LE out 12,
    nNodes := readU32LE out 16,      nAsserts := readU32LE out 20,
    nDtWords := readU32LE out 24,    nVars := readU32LE out 28,
    nClauses := readU32LE out 32,    nCnfSteps := readU32LE out 36,
    theoryMask := readU32LE out 40,  isLinear := readU32LE out 44,
    probOff := readU32LE out 48,     probLen := readU32LE out 52,
    certOff := readU32LE out 56,     certLen := readU32LE out 60,
    dimacsOff := readU32LE out 64,   dimacsLen := readU32LE out 68,
    nNodesX := readU32LE out 72,     unsatTrivial := readU32LE out 76,
    logicId := readU32LE out 80,     unsupFlags := readU32LE out 84,
    nPatterns := readU32LE out 88,   nNamed := readU32LE out 92,
    nCheckSats := readU32LE out 96,  annotOff := readU32LE out 100 }

private def extractProbRealLits (prob : ByteArray) : Except String (Array Rat) := do
  let pWords := (Array.range 16).map fun i => readU32LE prob (i * 4)
  let some ph := ProbHeader.ofWords? pWords | throw "ProbHeader.ofWords? failed"
  let nodeOff := ph.layout.nodeOff
  let litOff := ph.layout.litOff
  let mut out : Array Rat := #[]
  for ni in [0:ph.nNodes.toNat] do
    let opAr := readU32LE prob (nodeOff + ni * 16 + 8)
    if (opAr &&& 0xFFFF) == 0x003E then
      let a0 := (readU32LE prob (nodeOff + ni * 16)).toNat
      let a1 := (readU32LE prob (nodeOff + ni * 16 + 4)).toNat
      if a0 + a1 > ph.nLit.toNat then throw s!"PROB realLit[{ni}] OOB"
      let limbs := (List.range a1).map fun k =>
        let lo := (readU32LE prob (litOff + (a0 + k) * 8)).toUInt64
        let hi := (readU32LE prob (litOff + (a0 + k) * 8 + 4)).toUInt64
        lo ||| (hi <<< 32)
      let some q := limbsToRat? limbs
        | throw s!"PROB realLit[{ni}] failed canonical Cpc.Wire.limbsToRat?: {limbs}"
      out := out.push q
  return out

private def countProbDtTesters (prob : ByteArray) : Except String Nat := do
  let pWords := (Array.range 16).map fun i => readU32LE prob (i * 4)
  let some ph := ProbHeader.ofWords? pWords | throw "ProbHeader.ofWords? failed"
  let sortOff := ph.layout.sortOff
  let symOff := ph.layout.symOff
  let nodeOff := ph.layout.nodeOff
  let mut cnt : Nat := 0
  for ni in [0:ph.nNodes.toNat] do
    let a0 := (readU32LE prob (nodeOff + ni * 16)).toNat
    let a1 := (readU32LE prob (nodeOff + ni * 16 + 4)).toNat
    let opAr := readU32LE prob (nodeOff + ni * 16 + 8)
    let sid := (readU32LE prob (nodeOff + ni * 16 + 12)).toNat
    if (opAr &&& 0xFFFF) == 0x00A3 then
      if (opAr >>> 16) != 1 then
        throw s!"DT_TESTER[{ni}] must use canonical ArityCode::INLINE1 (1), got {opAr >>> 16}"
      if a0 ≥ ni then throw s!"DT_TESTER[{ni}] child a0={a0} >= self"
      if a1 ≥ ph.nSyms.toNat then throw s!"DT_TESTER[{ni}] ctorSym a1={a1} OOB"
      let xSid := (readU32LE prob (nodeOff + a0 * 16 + 12)).toNat
      let xKind := readU32LE prob (sortOff + xSid * 16 + 4)
      let rKind := readU32LE prob (sortOff + sid * 16 + 4)
      let symW1 := readU32LE prob (symOff + a1 * 16 + 4)
      let symRet := (readU32LE prob (symOff + a1 * 16 + 8)).toNat
      if xKind != 9 || rKind != 0 || (symW1 &&& 0xFF) != 2 || symRet != xSid then
        throw s!"DT_TESTER[{ni}] bad typing: xKind={xKind} rKind={rKind} symW1={symW1}"
      cnt := cnt + 1
  return cnt

private def validateAnnotSection (out prob : ByteArray) (s : SummaryView) :
    Except String Unit := do
  if s.nPatterns == 0 && s.nNamed == 0 then
    if s.annotOff != 0 then throw s!"expected annotOff=0 when no annots, got {s.annotOff}"
    return ()
  let off := s.annotOff.toNat
  if off + 16 > out.size then throw "annot header OOB"
  let nPat := (readU32LE out off).toNat
  let nPool := (readU32LE out (off + 4)).toNat
  let nNam := (readU32LE out (off + 8)).toNat
  if nPat != s.nPatterns.toNat || nNam != s.nNamed.toNat then
    throw s!"annot header count mismatch: {nPat}!={s.nPatterns} or {nNam}!={s.nNamed}"
  let poolAligned := nPool + (nPool % 2)
  let endOff := off + 16 + nPat * 16 + poolAligned * 4 + nNam * 8
  if endOff > out.size then throw "annot body OOB"
  let pWords := (Array.range 16).map fun i => readU32LE prob (i * 4)
  let some ph := ProbHeader.ofWords? pWords | throw "ProbHeader.ofWords? failed"
  let nodeOff := ph.layout.nodeOff
  let poolOff := off + 16 + nPat * 16
  for i in [0:nPat] do
    let eOff := off + 16 + i * 16
    let qTid := readU32LE out eOff
    let bTid := (readU32LE out (eOff + 4)).toNat
    let kPats := (readU32LE out (eOff + 8)).toNat
    let pOff := (readU32LE out (eOff + 12)).toNat
    if bTid ≥ ph.nNodes.toNat || kPats == 0 || pOff + kPats > nPool then
      throw s!"PatternEntry[{i}] invalid body={bTid} kPats={kPats} pOff={pOff}"
    if qTid != 0xFFFFFFFF then
      if qTid.toNat ≥ ph.nNodes.toNat then throw s!"PatternEntry[{i}] quantTid OOB"
      let qOp := (readU32LE prob (nodeOff + qTid.toNat * 16 + 8)) &&& 0xFFFF
      if qOp != 0x00A0 && qOp != 0x00A1 then
        throw s!"PatternEntry[{i}] quantTid={qTid} not FORALL/EXISTS (op={qOp})"
    for j in [0:kPats] do
      let ptid := (readU32LE out (poolOff + (pOff + j) * 4)).toNat
      if ptid ≥ ph.nNodes.toNat then throw s!"PatternEntry[{i}] pat[{j}]={ptid} OOB"
  let namOff := poolOff + poolAligned * 4
  for i in [0:nNam] do
    let tid := (readU32LE out (namOff + i * 8 + 4)).toNat
    if tid ≥ ph.nNodes.toNat then throw s!"NamedEntry[{i}] tid={tid} OOB"

private def validateProbAndCertHeaders (prob cert : ByteArray) (s : SummaryView) :
    Except String Unit := do
  if prob.size < 64 || cert.size < 64 then throw "PROB or CERT smaller than 64 bytes"
  let pWords := (Array.range 16).map fun i => readU32LE prob (i * 4)
  let some ph := ProbHeader.ofWords? pWords | throw "ProbHeader.ofWords? failed"
  if !ph.headerValid then throw "ProbHeader.headerValid == false"
  if ph.layout.totalBytes != prob.size || ph.probBytes.toNat != prob.size then
    throw s!"PROB size mismatch: layout={ph.layout.totalBytes} hdr={ph.probBytes} buf={prob.size}"
  if ph.nSorts != s.nSorts || ph.nSyms != s.nSyms || ph.nNodes != s.nNodes ||
     ph.nAsserts != s.nAsserts || ph.nDt != s.nDtWords then
    throw "PROB header counts do not match FrontendSummary"
  let _ ← extractProbRealLits prob
  let _ ← countProbDtTesters prob
  let cWords := (Array.range 16).map fun i => readU32LE cert (i * 4)
  let some ch := CertHeader.ofWords? cWords | throw "CertHeader.ofWords? failed"
  if !ch.headerValid then throw "CertHeader.headerValid == false"
  if ch.layout.totalBytes != cert.size then
    throw s!"CERT size mismatch: layout={ch.layout.totalBytes} buf={cert.size}"
  if ch.nNodesX != s.nNodesX || ch.nSteps != s.nCnfSteps then
    throw "CERT header counts do not match FrontendSummary"
  if ch.auxBytes.toNat != s.nVars.toNat * 8 then
    throw s!"CERT AUX LitMap size mismatch: aux={ch.auxBytes} nVars={s.nVars}"
  let totNodes := ph.nNodes.toNat + ch.nNodesX.toNat
  let auxOff := ch.layout.auxOff
  for vi in [0:s.nVars.toNat] do
    let varId := (readU32LE cert (auxOff + vi * 8)).toNat
    let termId := (readU32LE cert (auxOff + vi * 8 + 4)).toNat
    if varId != vi + 1 || termId ≥ totNodes then
      throw s!"CERT AUX LitMap[{vi}] invalid: varId={varId} termId={termId} totNodes={totNodes}"
  let stepOff := ch.layout.stepOff
  let mut cur : Nat := 0
  for stepIdx in [0:ch.nSteps.toNat] do
    if cur + 4 > ch.stepWords.toNat then throw s!"STEP[{stepIdx}] truncated header"
    let concl := readU32LE cert (stepOff + (cur + 1) * 4)
    let nPrem := (readU32LE cert (stepOff + (cur + 2) * 4)).toNat
    let nArg := (readU32LE cert (stepOff + (cur + 3) * 4)).toNat
    if concl.toNat ≥ totNodes then throw s!"STEP[{stepIdx}] concl OOB {concl} >= {totNodes}"
    if cur + 4 + nPrem + nArg > ch.stepWords.toNat then throw s!"STEP[{stepIdx}] truncated body"
    for j in [0:nPrem] do
      let pf := (readU32LE cert (stepOff + (cur + 4 + j) * 4)).toNat
      if pf ≥ stepIdx then throw s!"STEP[{stepIdx}] non-causal prem {pf}"
    cur := cur + 4 + nPrem + nArg
  if cur != ch.stepWords.toNat then throw s!"STEP stream word mismatch {cur} != {ch.stepWords}"

private def smtPropTseitin : String :=
  "(set-logic QF_UF)\n" ++
  "(declare-const p Bool)\n(declare-const q Bool)\n(declare-const r Bool)\n" ++
  "(assert (let ((a (and p (not (not q)))) (b (=> q r))) " ++
  "  (and (or a b) (xor p r) (= (ite p q r) (and true r)))))\n" ++
  "(check-sat)\n"

private def smtUfDefineFun : String :=
  "(set-logic QF_UF)\n" ++
  "(declare-sort U 0)\n" ++
  "(declare-fun f (U U) U)\n" ++
  "(declare-const a U)\n(declare-const b U)\n(declare-const c U)\n" ++
  "(define-fun diag ((x U)) U (f x x))\n" ++
  "(assert (= (diag a) (f a a)))\n" ++
  "(assert (distinct a b c))\n" ++
  "(check-sat)\n"

private def smtLraLiaMixed : String :=
  "(set-logic QF_LIRA)\n" ++
  "(declare-const x Int)\n(declare-const y Real)\n" ++
  "(assert (and (<= (- 3) x 10) (< (/ x 2) (+ y 1.5)) (>= y 0.25)))\n" ++
  "(check-sat)\n"

private def smtNiaNonlin : String :=
  "(set-logic ALL)\n" ++
  "(declare-const x Int)\n(declare-const y Int)\n" ++
  "(assert (= (* x y) 12))\n(check-sat)\n"

private def smtBvOps : String :=
  "(set-logic QF_BV)\n" ++
  "(declare-const a (_ BitVec 8))\n(declare-const b (_ BitVec 8))\n" ++
  "(assert (bvult (bvadd a #x0f) (concat ((_ extract 3 0) b) #b1010)))\n" ++
  "(assert (= ((_ zero_extend 4) ((_ extract 3 0) a)) (_ bv42 8)))\n" ++
  "(assert (not (= (bvnot a) b)))\n(check-sat)\n"

private def smtDtMonoPar : String :=
  "(set-logic ALL)\n" ++
  "(declare-datatype Color ((Red) (Green) (Blue)))\n" ++
  "(declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))\n" ++
  "(declare-const c Color)\n" ++
  "(declare-const xs (List Int))\n" ++
  "(declare-const bs (List Bool))\n" ++
  "(define-fun non_empty ((l (List Int))) Bool ((_ is cons) l))\n" ++
  "(assert (or ((_ is Red) c) (is-Green c) (= xs (as nil (List Int)))))\n" ++
  "(assert (and (non_empty xs) (=> ((_ is cons) bs) (head bs)) (> (head xs) 0)))\n" ++
  "(check-sat)\n"

private def smtQuantAnnot : String :=
  "(set-logic UF)\n" ++
  "(declare-sort S 0)\n(declare-fun P (S) Bool)\n" ++
  "(declare-fun Q (S S) Bool)\n(declare-fun R (S) Bool)\n(declare-const a S)\n" ++
  "(assert (! (P a) :named pa_fact))\n" ++
  "(assert (=> pa_fact (forall ((x S) (y S)) " ++
  "  (! (=> (and (Q x y) (R y)) (P x)) :pattern ((P x)) :pattern ((Q x y) (R y)) " ++
  "     :named q_body :qid q_all))))\n" ++
  "(assert (exists ((y S)) (= y a)))\n(check-sat)\n"

private def smtTrivialUnsat : String :=
  "(declare-const p Bool)\n(assert (and p (not true)))\n(check-sat)\n"

private def smtBigDecimal : String :=
  "(set-logic QF_LIRA)\n" ++
  "(declare-const r Real)\n" ++
  "(assert (> r 123456789012345678901234567890.125))\n" ++
  "(assert (< r 999999999999999999999999999999.75))\n" ++
  "(assert (not (= r 0.000000000000000000000000000001)))\n" ++
  "(assert (not (= r 0.000000000000000000000000000000)))\n" ++
  "(assert (< (/ 100000000000000000000000000001 3) r))\n" ++
  "(check-sat)\n"

private def smtArrayUnsupFlag : String :=
  "(set-logic QF_ALIA)\n" ++
  "(declare-const arr (Array Int Int))\n" ++
  "(declare-const idx Int)\n" ++
  "(assert (= (select (store arr idx 42) idx) " ++
  "           (select ((as const (Array Int Int)) 0) idx)))\n" ++
  "(check-sat)\n"

private def smtIncrScopes : String :=
  "(set-info :smt-lib-version 2.6)\n" ++
  "(set-option :produce-models true)\n" ++
  "(set-logic QF_LIA)\n" ++
  "(declare-const x Int)\n" ++
  "(assert (> x 0))\n" ++
  "(push 1)\n" ++
  "  (declare-const y Int)\n" ++
  "  (assert false)\n" ++
  "  (check-sat)\n" ++
  "(pop 1)\n" ++
  "(push 1)\n" ++
  "  (declare-const y Bool)\n" ++
  "  (assert y)\n" ++
  "  (check-sat)\n" ++
  "(pop 1)\n" ++
  "(check-sat-assuming (false))\n" ++
  "(check-sat)\n" ++
  "(push)\n" ++
  "  (assert (< x 10))\n" ++
  "  (check-sat)\n" ++
  "  (get-value (x))\n" ++
  "  (get-model)\n" ++
  "  (echo \"done\")\n" ++
  "(pop)\n" ++
  "(exit)\n"

private def smtResetAndGlobal : String :=
  "(set-logic QF_UF)\n" ++
  "(declare-const dead_sym Bool)\n" ++
  "(assert false)\n" ++
  "(reset)\n" ++
  "(set-logic QF_LIA)\n" ++
  "(declare-const x Int)\n" ++
  "(assert false)\n" ++
  "(push 1)\n" ++
  "  (declare-const tmp Int)\n" ++
  "  (assert (= tmp 1))\n" ++
  "(reset-assertions)\n" ++
  "(set-option :global-declarations true)\n" ++
  "(push 1)\n" ++
  "  (declare-const g Int)\n" ++
  "  (assert false)\n" ++
  "(pop 1)\n" ++
  "(define-const g_plus_x Int (+ g x))\n" ++
  "(assert (> g_plus_x 5))\n" ++
  "(check-sat)\n"

open LeanQbeTest.T.Common.StrUtil (runCmdIO)

private def ubsanDriverC : String :=
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "extern uint64_t sundance_frontend_bytes(uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t,uint64_t);\n" ++
  "extern uint64_t sundance_frontend_query_bytes(uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t,uint64_t);\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 5) return 1;\n" ++
  "  FILE *fi = fopen(argv[1], \"rb\"); if (!fi) return 2;\n" ++
  "  fseek(fi, 0, SEEK_END); long n = ftell(fi); fseek(fi, 0, SEEK_SET);\n" ++
  "  uint8_t *inb = (uint8_t *)calloc((size_t)(n > 0 ? n : 1), 1);\n" ++
  "  if (n > 0 && fread(inb, 1, (size_t)n, fi) != (size_t)n) return 3;\n" ++
  "  fclose(fi);\n" ++
  "  size_t ocap = (size_t)strtoull(argv[3], NULL, 10);\n" ++
  "  size_t hcap = (size_t)strtoull(argv[4], NULL, 10);\n" ++
  "  uint8_t *outb = (uint8_t *)calloc(ocap > 0 ? ocap : 1, 1);\n" ++
  "  uint8_t *heap = (uint8_t *)calloc(hcap > 0 ? hcap : 1, 1);\n" ++
  "  uint64_t rc = 0;\n" ++
  "  if (argc >= 6) {\n" ++
  "    uint64_t q = (uint64_t)strtoull(argv[5], NULL, 10);\n" ++
  "    rc = sundance_frontend_query_bytes((uint64_t)(uintptr_t)inb,\n" ++
  "      ((uint64_t)n) | (q << 32), (uint64_t)(uintptr_t)outb, (uint64_t)ocap,\n" ++
  "      (uint64_t)(uintptr_t)heap, (uint64_t)hcap);\n" ++
  "  } else {\n" ++
  "    rc = sundance_frontend_bytes((uint64_t)(uintptr_t)inb, (uint64_t)n,\n" ++
  "      (uint64_t)(uintptr_t)outb, (uint64_t)ocap,\n" ++
  "      (uint64_t)(uintptr_t)heap, (uint64_t)hcap);\n" ++
  "  }\n" ++
  "  FILE *fo = fopen(argv[2], \"wb\"); if (!fo) return 4;\n" ++
  "  if (ocap > 0 && fwrite(outb, 1, ocap, fo) != ocap) return 5;\n" ++
  "  fclose(fo); printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(inb); free(outb); free(heap); return 0;\n" ++
  "}\n"

private def frontendAbi (outCap heapCap : Nat) : NativeAbi :=
  { args := #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    scratch := #[outCap, heapCap]
    outs := #[(0, outCap)] }

private def frontendQueryAbi (inLen qIdx outCap heapCap : Nat) : NativeAbi :=
  let packed : UInt64 := inLen.toUInt64 ||| (qIdx.toUInt64 <<< 32)
  { args := #[.ptr 0, .imm packed, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    scratch := #[outCap, heapCap]
    outs := #[(0, outCap)] }

private def runFrontendVM (fm : FlatModule) (inp : ByteArray) (outCap heapCap : Nat)
    (queryIdx? : Option Nat := none) : Except String (UInt64 × ByteArray) :=
  let (fnName, abi) := match queryIdx? with
    | none => ("sundance_frontend_bytes", frontendAbi outCap heapCap)
    | some q => ("sundance_frontend_query_bytes", frontendQueryAbi inp.size q outCap heapCap)
  match interpFlatCallBA fm fnName abi #[inp] 15000000 with
  | .ok rc outs =>
    match outs[0]? with
    | some out => .ok (rc, out)
    | none => .error "InterpVM returned empty outs"
  | .outOfFuel => .error "InterpVM outOfFuel"
  | .ub => .error "InterpVM ub"
  | .badAbi => .error "InterpVM badAbi"

private def summaryWireEq (a b : SummaryView) : Bool :=
  a.status == b.status && a.errCode == b.errCode &&
  a.nSorts == b.nSorts && a.nSyms == b.nSyms &&
  a.nNodes == b.nNodes && a.nAsserts == b.nAsserts &&
  a.nDtWords == b.nDtWords && a.nVars == b.nVars &&
  a.nClauses == b.nClauses && a.nCnfSteps == b.nCnfSteps &&
  a.theoryMask == b.theoryMask && a.isLinear == b.isLinear &&
  a.probOff == b.probOff && a.probLen == b.probLen &&
  a.certOff == b.certOff && a.certLen == b.certLen &&
  a.dimacsOff == b.dimacsOff && a.dimacsLen == b.dimacsLen &&
  a.nNodesX == b.nNodesX && a.unsatTrivial == b.unsatTrivial &&
  a.unsupFlags == b.unsupFlags

private def failClosedCases : Array (String × String × UInt32) :=
  #[ ("neg_syntax", "(assert (and)", 2)
   , ("neg_undef", "(assert unknown_sym)", 3)
   , ("neg_extract_oob",
      "(declare-const a (_ BitVec 8))\n(assert (= ((_ extract 8 0) a) (_ bv0 9)))", 4)
   , ("neg_repeat_zero",
      "(declare-const a (_ BitVec 8))\n(assert (= ((_ repeat 0) a) a))", 4)
   , ("neg_divisible_zero",
      "(declare-const x Int)\n(assert ((_ divisible 0) x))", 4)
   , ("neg_dt_tester_wrong_sort",
      "(declare-datatype Color ((Red) (Blue)))\n(declare-datatype Bit ((B0) (B1)))\n" ++
      "(declare-const b Bit)\n(assert ((_ is Red) b))", 4)
   , ("neg_pop_underflow_0", "(pop 1)", 2)
   , ("neg_pop_underflow_2", "(push 1)\n(assert true)\n(pop 2)", 2)
   , ("neg_pop_underflow_post_cs", "(push 1)\n(assert true)\n(check-sat)\n(pop 2)", 2)
   , ("neg_pop_after_reset_asserts",
      "(push 1)\n(assert true)\n(reset-assertions)\n(pop 1)", 2)
   , ("neg_popped_sym_out_of_scope",
      "(push 1)\n(declare-const scoped_x Int)\n(pop 1)\n(assert (= scoped_x 1))", 3)
   , ("neg_empty_pattern",
      "(declare-const x Int)\n(assert (forall ((y Int)) (! (= y x) :pattern ())))", 2)
   , ("neg_define_fun_rec",
      "(define-fun-rec fact ((n Int)) Int (ite (<= n 0) 1 (* n (fact (- n 1)))))", 9)
   , ("neg_define_funs_rec",
      "(define-funs-rec ((f ((x Int)) Int)) ((f x)))", 9)
   , ("neg_declare_codatatypes",
      "(declare-codatatypes ((Stream 0)) (((scons (hd Int) (tl Stream)))))", 9)
   , ("neg_match_term",
      "(declare-datatype Bit ((B0) (B1)))\n(declare-const b Bit)\n" ++
      "(assert (match b ((B0 true) (B1 false))))", 9)
   , ("neg_logic_nia", "(set-logic QF_NIA)\n(check-sat)", 9)
   , ("neg_logic_nra", "(set-logic QF_NRA)\n(check-sat)", 9)
   , ("neg_logic_strings", "(set-logic QF_S)\n(check-sat)", 9)
   , ("neg_logic_slia", "(set-logic QF_SLIA)\n(check-sat)", 9)
   , ("neg_logic_fp", "(set-logic QF_FP)\n(check-sat)", 9)
   , ("neg_logic_horn", "(set-logic HORN)\n(check-sat)", 9)
   , ("neg_unsup_option", "(set-option :bogus-option true)\n(check-sat)", 9)
   , ("neg_unsup_indexed", "(declare-const x Int)\n(assert ((_ bogus_idx 4) x))", 9)
   , ("neg_unknown_cmd", "(completely-unknown-command 1 2 3)", 9)
   ]

/-! ## 5. Live PrintC ASan+UBSan Stress Test & Bit-Exact InterpVM Parity -/

#eval show MetaM Unit from do
  let fm := FlatModule.ofModule sundanceFrontendMod
  let cSrc ← match PrintC.ppTModule sundanceFrontendMod with
    | .ok s => pure s
    | .error e => throwError "PrintC.ppTModule failed: {e}"
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_fe_{stamp}"
  IO.FS.createDirAll dir
  try
    let cFile := dir / "sundance_fe.c"
    let drvFile := dir / "sundance_drv.c"
    let binUb := dir / "sundance_ubsan"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile drvFile ubsanDriverC
    let _ ← runCmdIO "/usr/bin/gcc" #["-std=c99", "-O2", "-fsanitize=address,undefined",
      "-fno-sanitize-recover=all", "-I", "LeanQbe/T/Runtime",
      cFile.toString, drvFile.toString, "-o", binUb.toString]

    let runNative (tag : String) (inp : ByteArray) (ocap hcap : Nat)
        (qIdx? : Option Nat := none) : IO (UInt64 × ByteArray) := do
      let inF := dir / s!"{tag}.in"
      let outF := dir / s!"{tag}.out"
      IO.FS.writeBinFile inF inp
      let baseArgs := #[inF.toString, outF.toString, toString ocap, toString hcap]
      let args := match qIdx? with
        | none => baseArgs
        | some q => baseArgs.push (toString q)
      let stdout ← runCmdIO binUb.toString args
      let rc : UInt64 := if stdout.trimAscii.toString == "RC=1" then 1 else 0
      let outBytes ← IO.FS.readBinFile outF
      return (rc, outBytes)

    let checkCase (tag : String) (inp : ByteArray) (ocap hcap : Nat) (wantOk : Bool)
        (qIdx? : Option Nat := none) :
        MetaM (SummaryView × ByteArray × ByteArray × ByteArray × ByteArray) := do
      let (rcC, outC) ← runNative tag inp ocap hcap qIdx?
      let (rcVm, outVm) ← match runFrontendVM fm inp ocap hcap qIdx? with
        | .ok r => pure r
        | .error e => throwError "InterpVM failed on '{tag}': {e}"
      unless rcC == rcVm do
        throwError "rc mismatch on '{tag}': C={rcC} VM={rcVm}"
      unless outC == outVm do
        throwError "BIT-EXACT output mismatch between PrintC ASan/UBSan and InterpVM on '{tag}'"
      let wantRc : UInt64 := if wantOk then 1 else 0
      unless rcC == wantRc do
        let s := decodeSummary outC
        throwError "unexpected rc on '{tag}': got {rcC}, expected {wantRc} (err={s.errCode})"
      let s := decodeSummary outC
      if wantOk then
        let prob := outC.extract s.probOff.toNat (s.probOff.toNat + s.probLen.toNat)
        let cert := outC.extract s.certOff.toNat (s.certOff.toNat + s.certLen.toNat)
        let dimacs := outC.extract s.dimacsOff.toNat (s.dimacsOff.toNat + s.dimacsLen.toNat)
        match validateProbAndCertHeaders prob cert s with
        | .ok () => pure ()
        | .error e => throwError "wire validation failed on '{tag}': {e}"
        match validateAnnotSection outC prob s with
        | .ok () => pure ()
        | .error e => throwError "annot validation failed on '{tag}': {e}"
        let dimStr := String.fromUTF8! dimacs
        unless dimStr.startsWith s!"p cnf {s.nVars} {s.nClauses}\n" do
          throwError "DIMACS header mismatch on '{tag}': {dimStr}"
        return (s, prob, cert, dimacs, outC)
      else
        unless s.status == 0 && s.errCode != 0 do
          throwError "expected nonzero errCode on negative case '{tag}', got {repr s}"
        return (s, ByteArray.empty, ByteArray.empty, ByteArray.empty, outC)

    let ocap := 65536
    let hcap := 262144
    let (sProp, probProp, certProp, dmProp, _) ←
      checkCase "prop_tseitin" smtPropTseitin.toUTF8 ocap hcap true
    unless sProp.nVars ≥ 6 && sProp.nClauses ≥ 15 && sProp.nCnfSteps ≥ 15 &&
           sProp.isLinear == 1 && sProp.logicId == 3 && sProp.unsupFlags == 0 do
      throwError "prop_tseitin unexpected summary: {repr sProp}"

    let (sUf, _, _, _, _) ← checkCase "uf_define_fun" smtUfDefineFun.toUTF8 ocap hcap true
    unless (sUf.theoryMask &&& 1) != 0 && sUf.isLinear == 1 && sUf.logicId == 3 do
      throwError "uf_define_fun unexpected theory/lin: {repr sUf}"

    let (sLira, _, _, _, _) ← checkCase "lra_lia_mixed" smtLraLiaMixed.toUTF8 ocap hcap true
    unless (sLira.theoryMask &&& 6) == 6 && sLira.isLinear == 1 && sLira.logicId == 8 do
      throwError "lra_lia_mixed unexpected theory/lin: {repr sLira}"

    let (sNia, _, _, _, _) ← checkCase "nia_nonlin" smtNiaNonlin.toUTF8 ocap hcap true
    unless (sNia.theoryMask &&& 2) != 0 && sNia.isLinear == 0 && (sNia.unsupFlags &&& 2) != 0 do
      throwError "nia_nonlin expected isLinear=0 & UNSUP_NONLINEAR: {repr sNia}"

    let (sBv, _, _, _, _) ← checkCase "bv_ops" smtBvOps.toUTF8 ocap hcap true
    unless (sBv.theoryMask &&& 8) != 0 && sBv.logicId == 9 do
      throwError "bv_ops expected THEORY_BV & QF_BV: {repr sBv}"

    let (sDt, probDt, certDt, dmDt, _) ←
      checkCase "dt_mono_par" smtDtMonoPar.toUTF8 ocap hcap true
    unless (sDt.theoryMask &&& 16) != 0 && sDt.nDtWords > 0 do
      throwError "dt_mono_par expected THEORY_DT & nDtWords>0: {repr sDt}"
    let nDtTesters ← match countProbDtTesters probDt with
      | .ok n => pure n
      | .error e => throwError "countProbDtTesters failed: {e}"
    unless nDtTesters ≥ 4 do
      throwError "dt_mono_par expected >= 4 canonical INLINE1 DT_TESTER nodes, got {nDtTesters}"

    let (sQ, _, _, _, _) ← checkCase "quant_annot" smtQuantAnnot.toUTF8 ocap hcap true
    unless (sQ.theoryMask &&& 64) != 0 && sQ.nPatterns == 2 && sQ.nNamed == 2 do
      throwError "quant_annot expected THEORY_QUANT, nPatterns=2, nNamed=2: {repr sQ}"

    let (sUns, _, _, dmUns, _) ← checkCase "trivial_unsat" smtTrivialUnsat.toUTF8 ocap hcap true
    unless sUns.unsatTrivial == 1 && (String.fromUTF8! dmUns).endsWith "\n0\n" do
      throwError "trivial_unsat expected unsatTrivial=1 & empty clause: {repr sUns}"

    -- Exact >64-bit / >18-digit decimal parsing via limbsToRat? (zero silent truncation!)
    let (_, probDec, _, _, _) ← checkCase "big_decimal" smtBigDecimal.toUTF8 ocap hcap true
    let decRats ← match extractProbRealLits probDec with
      | .ok rs => pure rs
      | .error e => throwError "extractProbRealLits failed: {e}"
    let wantR1 : Rat := (123456789012345678901234567890125 : Int) / (1000 : Int)
    let wantR2 : Rat := (99999999999999999999999999999975 : Int) / (100 : Int)
    let wantR3 : Rat := (1 : Int) / ((10 : Int) ^ (30 : Nat))
    let wantR4 : Rat := 0
    let wantR5 : Rat := (100000000000000000000000000001 : Int) / (1 : Int)
    unless decRats.contains wantR1 && decRats.contains wantR2 &&
           decRats.contains wantR3 && decRats.contains wantR4 && decRats.contains wantR5 do
      throwError "big_decimal exact rational mismatch: got {decRats.toList}"

    -- Exceeding cap_tmp_limbs on >2500-digit decimal fails closed with FeErr::OVERFLOW (7)
    let hugeDigits := String.ofList (List.replicate 2600 '9')
    let smtDecOverflow := s!"(declare-const r Real)\n(assert (> r {hugeDigits}.5))\n"
    let (sOv, _, _, _, _) ← checkCase "neg_dec_overflow" smtDecOverflow.toUTF8 ocap hcap false
    unless sOv.errCode == 7 do
      throwError "neg_dec_overflow expected FeErr::OVERFLOW (7), got {sOv.errCode}"

    -- Array logic & UNSUP_ARRAY summary exposure
    let (sArr, _, _, _, _) ← checkCase "array_unsup_flag" smtArrayUnsupFlag.toUTF8 ocap hcap true
    unless sArr.logicId == 22 && (sArr.theoryMask &&& 32) != 0 && (sArr.unsupFlags &&& 1) != 0 do
      throwError "array_unsup_flag expected QF_ALIA & UNSUP_ARRAY: {repr sArr}"

    -- Incremental push/pop/check-sat-assuming/multi-check-sat queries (0..4) + trailing pop/exit
    let (sQ0, _, _, _, _) ← checkCase "incr_q0" smtIncrScopes.toUTF8 ocap hcap true (some 0)
    let (sQ1, _, _, _, _) ← checkCase "incr_q1" smtIncrScopes.toUTF8 ocap hcap true (some 1)
    let (sQ2, _, _, _, _) ← checkCase "incr_q2" smtIncrScopes.toUTF8 ocap hcap true (some 2)
    let (sQ3, _, _, _, _) ← checkCase "incr_q3" smtIncrScopes.toUTF8 ocap hcap true (some 3)
    let (sQ4, probQ4, _, _, _) ← checkCase "incr_q4" smtIncrScopes.toUTF8 ocap hcap true (some 4)
    let (sDef, probDef, _, _, _) ← checkCase "incr_default" smtIncrScopes.toUTF8 ocap hcap true
    unless sQ0.unsatTrivial == 1 && sQ0.nAsserts == 2 &&
           sQ1.unsatTrivial == 0 && sQ1.nAsserts == 2 &&
           sQ2.unsatTrivial == 1 && sQ2.nAsserts == 2 &&
           sQ3.unsatTrivial == 0 && sQ3.nAsserts == 1 &&
           sQ4.unsatTrivial == 0 && sQ4.nAsserts == 2 &&
           sDef.nCheckSats == 5 && probDef == probQ4 do
      throwError ("incr_scopes query mismatch: " ++
        s!"q0={repr sQ0} q1={repr sQ1} q2={repr sQ2} q3={repr sQ3} q4={repr sQ4} def={repr sDef}")
    let (sBadQ, _, _, _, _) ←
      checkCase "neg_incr_oob_q" smtIncrScopes.toUTF8 ocap hcap false (some 5)
    unless sBadQ.errCode == 2 do
      throwError "neg_incr_oob_q expected FeErr::SYNTAX (2), got {sBadQ.errCode}"

    -- reset, reset-assertions, define-const & :global-declarations true
    let (sRst, _, _, _, _) ← checkCase "reset_and_global" smtResetAndGlobal.toUTF8 ocap hcap true
    unless sRst.unsatTrivial == 0 && sRst.logicId == 4 && sRst.nAsserts == 1 do
      throwError "reset_and_global unexpected summary: {repr sRst}"

    -- Zero-copy CPC1 PROB roundtrip: feeding PROB bytes back MUST be 100% bit-exact!
    let (sProp2, probProp2, certProp2, dmProp2, _) ←
      checkCase "cpc1_rt_prop" probProp ocap hcap true
    unless summaryWireEq sProp2 sProp && sProp2.logicId == 0 &&
           probProp2 == probProp && certProp2 == certProp && dmProp2 == dmProp do
      throwError "CPC1 roundtrip mismatch on prop_tseitin"

    let (sDt2, probDt2, certDt2, dmDt2, _) ←
      checkCase "cpc1_rt_dt" probDt ocap hcap true
    unless summaryWireEq sDt2 sDt && sDt2.logicId == 0 &&
           probDt2 == probDt && certDt2 == certDt && dmDt2 == dmDt do
      throwError "CPC1 roundtrip mismatch on dt_mono_par"

    -- Adversarial & fail-closed negative tests (exact FeErr codes + ASan/UBSan + InterpVM parity!)
    let badCpc1 := ByteArray.mk #[0x43, 0x50, 0x43, 0x31, 0x01, 0x00, 0x00, 0x00] ++
      ByteArray.mk (Array.replicate 56 0xFF)
    let (sBadCpc, _, _, _, _) ← checkCase "neg_bad_cpc1" badCpc1 ocap hcap false
    unless sBadCpc.errCode == 6 do
      throwError "neg_bad_cpc1 expected FeErr::BAD_CPC1 (6), got {sBadCpc.errCode}"
    let (sOom, _, _, _, _) ← checkCase "neg_small_heap" smtPropTseitin.toUTF8 ocap 4096 false
    unless sOom.errCode == 1 do
      throwError "neg_small_heap expected FeErr::OOM (1), got {sOom.errCode}"
    let (sSmallOut, _, _, _, _) ← checkCase "neg_small_out" smtPropTseitin.toUTF8 112 hcap false
    unless sSmallOut.errCode == 8 do
      throwError "neg_small_out expected FeErr::BUF_TOO_SMALL (8), got {sSmallOut.errCode}"

    for (tag, smt, wantErr) in failClosedCases do
      let (sn, _, _, _, _) ← checkCase tag smt.toUTF8 ocap hcap false
      unless sn.errCode == wantErr do
        throwError "negative case '{tag}' expected FeErr={wantErr}, got {sn.errCode}"

    IO.println (s!"[ok] Sundance SUN-ROAD-1 Frontend: {sundanceFrontendMod.fns.length} fns, " ++
      "45 fixtures PrintC ASan+UBSan + InterpVM bit-exact PASS!")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.SundanceFrontendTest
