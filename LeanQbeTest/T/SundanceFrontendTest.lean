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
  | .ok hdr => (hdr.splitOn "sundance_frontend_bytes(").length > 1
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
    nNodesX := readU32LE out 72,     unsatTrivial := readU32LE out 76 }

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
  let nodeOff := ph.layout.nodeOff
  let litOff := ph.layout.litOff
  for ni in [0:ph.nNodes.toNat] do
    let opAr := readU32LE prob (nodeOff + ni * 16 + 8)
    if (opAr &&& 0xFFFF) == 0x0013 then
      let a0 := (readU32LE prob (nodeOff + ni * 16)).toNat
      let a1 := (readU32LE prob (nodeOff + ni * 16 + 4)).toNat
      if a0 + a1 > ph.nLit.toNat then throw s!"PROB realLit[{ni}] OOB"
      let limbs := (List.range a1).map fun k =>
        let lo := (readU32LE prob (litOff + (a0 + k) * 8)).toUInt64
        let hi := (readU32LE prob (litOff + (a0 + k) * 8 + 4)).toUInt64
        lo ||| (hi <<< 32)
      if (limbsToRat? limbs).isNone then
        throw s!"PROB realLit[{ni}] failed canonical Cpc.Wire.limbsToRat?: {limbs}"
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
  "(set-logic QF_NIA)\n" ++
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
  "(assert (or ((_ is Red) c) (is-Green c) (= xs (as nil (List Int)))))\n" ++
  "(assert (=> ((_ is cons) xs) (> (head xs) 0)))\n(check-sat)\n"

private def smtQuantAnnot : String :=
  "(set-logic UF)\n" ++
  "(declare-sort S 0)\n(declare-fun P (S) Bool)\n(declare-const a S)\n" ++
  "(assert (forall ((x S)) (! (P x) :pattern ((P x)) :qid q_all)))\n" ++
  "(assert (exists ((y S)) (= y a)))\n(check-sat)\n"

private def smtTrivialUnsat : String :=
  "(declare-const p Bool)\n(assert (and p (not true)))\n(check-sat)\n"

private def runCmdChecked (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout

private def ubsanDriverC : String :=
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "extern uint64_t sundance_frontend_bytes(uint64_t,uint64_t,uint64_t," ++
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
  "  uint64_t rc = sundance_frontend_bytes((uint64_t)(uintptr_t)inb, (uint64_t)n,\n" ++
  "    (uint64_t)(uintptr_t)outb, (uint64_t)ocap,\n" ++
  "    (uint64_t)(uintptr_t)heap, (uint64_t)hcap);\n" ++
  "  FILE *fo = fopen(argv[2], \"wb\"); if (!fo) return 4;\n" ++
  "  if (ocap > 0 && fwrite(outb, 1, ocap, fo) != ocap) return 5;\n" ++
  "  fclose(fo); printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(inb); free(outb); free(heap); return 0;\n" ++
  "}\n"

private def frontendAbi (outCap heapCap : Nat) : NativeAbi :=
  { args := #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    scratch := #[outCap, heapCap]
    outs := #[(0, outCap)] }

private def runFrontendVM (fm : FlatModule) (inp : ByteArray) (outCap heapCap : Nat) :
    Except String (UInt64 × ByteArray) :=
  match interpFlatCallBA fm "sundance_frontend_bytes" (frontendAbi outCap heapCap)
      #[inp] 5000000 with
  | .ok rc outs =>
    match outs[0]? with
    | some out => .ok (rc, out)
    | none => .error "InterpVM returned empty outs"
  | .outOfFuel => .error "InterpVM outOfFuel"
  | .ub => .error "InterpVM ub"
  | .badAbi => .error "InterpVM badAbi"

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
    let _ ← runCmdChecked "/usr/bin/gcc" #["-std=c99", "-O2", "-fsanitize=address,undefined",
      "-fno-sanitize-recover=all", "-I", "LeanQbe/T/Runtime",
      cFile.toString, drvFile.toString, "-o", binUb.toString]

    let runNative (tag : String) (inp : ByteArray) (ocap hcap : Nat) :
        IO (UInt64 × ByteArray) := do
      let inF := dir / s!"{tag}.in"
      let outF := dir / s!"{tag}.out"
      IO.FS.writeBinFile inF inp
      let stdout ← runCmdChecked binUb.toString
        #[inF.toString, outF.toString, toString ocap, toString hcap]
      let rc : UInt64 := if stdout.trimAscii.toString == "RC=1" then 1 else 0
      let outBytes ← IO.FS.readBinFile outF
      return (rc, outBytes)

    let checkCase (tag : String) (inp : ByteArray) (ocap hcap : Nat) (wantOk : Bool) :
        MetaM (SummaryView × ByteArray × ByteArray × ByteArray) := do
      let (rcC, outC) ← runNative tag inp ocap hcap
      let (rcVm, outVm) ← match runFrontendVM fm inp ocap hcap with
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
        let dimStr := String.fromUTF8! dimacs
        unless dimStr.startsWith s!"p cnf {s.nVars} {s.nClauses}\n" do
          throwError "DIMACS header mismatch on '{tag}': {dimStr}"
        return (s, prob, cert, dimacs)
      else
        unless s.status == 0 && s.errCode != 0 do
          throwError "expected nonzero errCode on negative case '{tag}', got {repr s}"
        return (s, ByteArray.empty, ByteArray.empty, ByteArray.empty)

    let ocap := 65536
    let hcap := 262144
    let (sProp, probProp, certProp, dmProp) ←
      checkCase "prop_tseitin" smtPropTseitin.toUTF8 ocap hcap true
    unless sProp.nVars ≥ 6 && sProp.nClauses ≥ 15 && sProp.nCnfSteps ≥ 15 && sProp.isLinear == 1 do
      throwError "prop_tseitin unexpected summary: {repr sProp}"

    let (sUf, _, _, _) ← checkCase "uf_define_fun" smtUfDefineFun.toUTF8 ocap hcap true
    unless (sUf.theoryMask &&& 1) != 0 && sUf.isLinear == 1 do
      throwError "uf_define_fun unexpected theory/lin: {repr sUf}"

    let (sLira, _, _, _) ← checkCase "lra_lia_mixed" smtLraLiaMixed.toUTF8 ocap hcap true
    unless (sLira.theoryMask &&& 6) == 6 && sLira.isLinear == 1 do
      throwError "lra_lia_mixed unexpected theory/lin: {repr sLira}"

    let (sNia, _, _, _) ← checkCase "nia_nonlin" smtNiaNonlin.toUTF8 ocap hcap true
    unless (sNia.theoryMask &&& 2) != 0 && sNia.isLinear == 0 do
      throwError "nia_nonlin expected isLinear=0: {repr sNia}"

    let (sBv, _, _, _) ← checkCase "bv_ops" smtBvOps.toUTF8 ocap hcap true
    unless (sBv.theoryMask &&& 8) != 0 do
      throwError "bv_ops expected THEORY_BV: {repr sBv}"

    let (sDt, probDt, certDt, dmDt) ←
      checkCase "dt_mono_par" smtDtMonoPar.toUTF8 ocap hcap true
    unless (sDt.theoryMask &&& 16) != 0 && sDt.nDtWords > 0 do
      throwError "dt_mono_par expected THEORY_DT & nDtWords>0: {repr sDt}"

    let (sQ, _, _, _) ← checkCase "quant_annot" smtQuantAnnot.toUTF8 ocap hcap true
    unless (sQ.theoryMask &&& 64) != 0 do
      throwError "quant_annot expected THEORY_QUANT: {repr sQ}"

    let (sUns, _, _, dmUns) ← checkCase "trivial_unsat" smtTrivialUnsat.toUTF8 ocap hcap true
    unless sUns.unsatTrivial == 1 && (String.fromUTF8! dmUns).endsWith "\n0\n" do
      throwError "trivial_unsat expected unsatTrivial=1 & empty clause: {repr sUns}"

    -- Zero-copy CPC1 PROB roundtrip: feeding PROB bytes back MUST be 100% bit-exact!
    let (sProp2, probProp2, certProp2, dmProp2) ←
      checkCase "cpc1_rt_prop" probProp ocap hcap true
    unless sProp2 == sProp && probProp2 == probProp && certProp2 == certProp && dmProp2 == dmProp do
      throwError "CPC1 roundtrip mismatch on prop_tseitin"

    let (sDt2, probDt2, certDt2, dmDt2) ←
      checkCase "cpc1_rt_dt" probDt ocap hcap true
    unless sDt2 == sDt && probDt2 == probDt && certDt2 == certDt && dmDt2 == dmDt do
      throwError "CPC1 roundtrip mismatch on dt_mono_par"

    -- Adversarial fail-closed negative tests (0 ASan/UBSan errors + InterpVM parity!)
    let _ ← checkCase "neg_syntax" "(assert (and)".toUTF8 ocap hcap false
    let _ ← checkCase "neg_undef" "(assert unknown_sym)".toUTF8 ocap hcap false
    let badCpc1 := ByteArray.mk #[0x43, 0x50, 0x43, 0x31, 0x01, 0x00, 0x00, 0x00] ++
      ByteArray.mk (Array.replicate 56 0xFF)
    let _ ← checkCase "neg_bad_cpc1" badCpc1 ocap hcap false
    let _ ← checkCase "neg_small_heap" smtPropTseitin.toUTF8 ocap 4096 false
    let _ ← checkCase "neg_small_out" smtPropTseitin.toUTF8 96 hcap false
    let _ ← checkCase "neg_extract_oob"
      "(declare-const a (_ BitVec 8))\n(assert (= ((_ extract 8 0) a) (_ bv0 9)))".toUTF8
      ocap hcap false
    let _ ← checkCase "neg_repeat_zero"
      "(declare-const a (_ BitVec 8))\n(assert (= ((_ repeat 0) a) a))".toUTF8
      ocap hcap false
    let _ ← checkCase "neg_divisible_zero"
      "(declare-const x Int)\n(assert ((_ divisible 0) x))".toUTF8
      ocap hcap false

    IO.println (s!"[ok] Sundance P1-1 Frontend: {sundanceFrontendMod.fns.length} fns, " ++
      "15 fixtures PrintC ASan+UBSan + InterpVM bit-exact PASS!")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.SundanceFrontendTest
