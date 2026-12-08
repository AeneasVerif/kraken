/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Script.Parse
import LeanQbe.T.Examples.Cpc.Wire.WfCore
import LeanQbe.T.Examples.Cpc.Ref.Validate
import LeanQbe.T.Examples.Cpc.Stage1.HashCons
import LeanQbe.T.Examples.Cpc.Stage1.CpcParse
import LeanQbe.T.Examples.Cpc.Stage1.Holes
import LeanQbe.T.Examples.Cpc.Stage1.Lower
import LeanQbe.T.Examples.Cpc.Stage1.Emit
meta import LeanQbe.T.Examples.Cpc.Script.Parse
meta import LeanQbe.T.Examples.Cpc.Wire.WfCore
meta import LeanQbe.T.Examples.Cpc.Ref.Validate
meta import LeanQbe.T.Examples.Cpc.Stage1.HashCons
meta import LeanQbe.T.Examples.Cpc.Stage1.CpcParse
meta import LeanQbe.T.Examples.Cpc.Stage1.Holes
meta import LeanQbe.T.Examples.Cpc.Stage1.Lower
meta import LeanQbe.T.Examples.Cpc.Stage1.Emit

/-!
# CPC Stage-1 v0 Full 352-Proof Corpus, Fail-Closed & Linear Scaling Gate (`Stage1CorpusTest`)

1. Pure `#guard` unit checks verifying streaming byte lexing, explicit-stack S-expression
   parsing, fail-closed rejection of unknown/malformed commands and scope violations,
   hash-consing DAG sharing, holes-mode lowering, and Ruling 2 `CPC1` wire layouts.
2. Live `#eval` test suite compiling and byte-validating (`validateCpc1Bytes`) all `352 / 352`
   real cvc5 `.cpc` proofs (plus `9 / 9` `examples/*.cpc` proofs) from the read-only
   `smtlib-cpc-0.1.0` corpus, asserting `bv_bvult-large-triv <= 200` DAG nodes, `double 64`
   DAG immunity, and linear `O(n)` scaling from `1,000` to `100,000` synthetic commands.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.Stage1CorpusTest

open LeanQbe.T.Examples.Cpc.Stage1

/-! ## 1. Pure `#guard` Unit & Fail-Closed Tests -/

private def isErr {α : Type} : Except String α → Bool
  | .ok _ => false
  | .error _ => true

private def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

-- Canonical `Cpc.Script.Parse` lexer & S-expression fail-closed rejections
#guard match LeanQbe.T.Examples.Cpc.Script.parseSExprs "(a (b c)" with
  | .error _ => true | .ok _ => false
#guard match LeanQbe.T.Examples.Cpc.Script.parseSExprs "(a b))" with
  | .error _ => true | .ok _ => false
#guard match LeanQbe.T.Examples.Cpc.Script.tokenizeBytes "\"unclosed string".toUTF8 with
  | .error _ => true | .ok _ => false
#guard match LeanQbe.T.Examples.Cpc.Script.tokenizeBytes "|unclosed quoted".toUTF8 with
  | .error _ => true | .ok _ => false
#guard isErr (compileCpcString "(declare-const x String) (assert (= x \"\\u{30000}\"))")
#guard isErr (compileCpcString ":")

-- Fail-closed command parser rejections (zero silent drops!)
#guard isErr (compileCpcString "")
#guard isErr (compileCpcString "bare_top_atom")
#guard isErr (compileCpcString "(unknown-cmd 1 2)")
#guard isErr (compileCpcString "(anchor :step @p1)")
#guard isErr (compileCpcString "(declare-const x (_ BitVec 0))")
#guard isErr (compileCpcString "(declare-sort Parametric 1)")
#guard isErr (compileCpcString
  ("(declare-const p Bool)\n(assume-push @p1 p)\n" ++
   "(declare-const y Int)\n(step-pop @p2 :rule scope :premises (@p1))"))
#guard isErr (compileCpcString
  ("(declare-const p Bool)\n(assume-push @p1 p)\n" ++
   "(define @t1 () p)\n(step-pop @p2 :rule scope :premises (@p1))"))
#guard isErr (compileCpcString "(declare-const p Bool)\n(assume-push @p1 p)")
#guard isErr (compileCpcString
  "(declare-const p Bool)\n(step-pop @p1 :rule scope :premises (@p0))")
#guard isErr (compileCpcString
  ("(declare-const p Bool)\n(assume-push @p1 p)\n(step @p2 (= p p) :rule refl :args (p))\n" ++
   "(step-pop @p3 :rule scope :premises (@p2))\n(step @p4 (= p p) :rule symm :premises (@p2))"))
#guard isErr (compileCpcString
  "(declare-const p Bool)\n(step @p2 (= p p) :rule symm :premises (@p1))\n(assume @p1 (= p p))")
#guard isErr (compileCpcString
  "(declare-const p Bool)\n(step @p1 (= p p) :rule refl :args (p) :unknown-kw 1)")
#guard isErr (compileCpcString
  "(declare-const p Bool)\n(step @p1 false :rule trust :args (false))" .strictNoHoles)
#guard isErr (compileCpcString
  ("(declare-const x (_ BitVec 8))\n" ++
   "(step @p1 (= (bvult x (@bv 0 8)) false) :rule bv-ult-zero-2 :args (x 8))")
  .phase1Strict)

-- Minimal end-to-end compile + raw-byte Ruling 2 `DagWf` validation `#guard`
#guard
  match compileCpcString
    ("(declare-const p Bool)\n(assume @p1 p)\n(assume @p2 (not p))\n" ++
     "(step @p3 false :rule contra :premises (@p1 @p2))")
    .phase1Strict with
  | .error _ => false
  | .ok c =>
    c.prob.size % 8 == 0 &&
    c.cert.size % 8 == 0 &&
    c.nAsserts == 2 &&
    c.nLemmas == 0 &&
    c.nSteps == 3 &&
    c.endsInFalse &&
    isOk (validateCpc1Bytes c.in0 c.cert) &&
    (LeanQbe.T.Examples.Cpc.Wire.decodeProbWfBytes c.prob).isSome &&
    (LeanQbe.T.Examples.Cpc.Ref.validateByteArrays c.in0 c.cert).isSome

/-! ## 2. Live 352-Proof Corpus, `bv_bvult-large-triv`, & 1k..100k Linear-Scaling Suite -/

private meta def corpusRoot : String :=
  "/usr/local/google/home/andreser/.gemini/jetski/brain/ad74adeb-c945-4c68-8e5a-2fcbac9e36e8" ++
  "/scratch/cpc_study/src/smtlib-cpc-0.1.0"

private meta partial def collectCpcFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let mut files : Array System.FilePath := #[]
  for entry in entries do
    let m ← entry.path.metadata
    if m.type == .dir then
      let sub ← collectCpcFiles entry.path
      files := files ++ sub
    else if entry.path.extension == some "cpc" then
      files := files.push entry.path
  return files

private meta def assertCond (cond : Bool) (msg : String) : IO Unit := do
  if !cond then
    throw (IO.userError s!"Stage1CorpusTest FAILED: {msg}")

private meta def pushUtf8 (b : ByteArray) (s : String) : ByteArray := Id.run do
  let src := s.toUTF8
  let mut out := b
  for i in [0:src.size] do
    out := out.push src[i]!
  return out

/-- Generate a deterministic `d`-deep binary doubling DAG (`2^d` unfolded AST nodes, `O(d)`
shared `@t` commands) to verify exponential unfolding immunity (`double 64`). -/
private meta def genSyntheticDoubleBytes (d : Nat) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (d * 48 + 256)
  buf := pushUtf8 buf "(declare-const x (_ BitVec 8))\n(declare-const y (_ BitVec 8))\n"
  buf := pushUtf8 buf "(define @t0 () (bvadd x y))\n"
  for i in [1:d + 1] do
    let op := if i % 2 == 1 then "bvand" else "bvadd"
    buf := pushUtf8 buf s!"(define @t{i} () ({op} @t{i - 1} @t{i - 1}))\n"
  buf := pushUtf8 buf s!"(define @goal () (= @t{d} @t{d}))\n"
  buf := pushUtf8 buf "(assume @p0 (not @goal))\n"
  buf := pushUtf8 buf s!"(step @p1 @goal :rule refl :args (@t{d}))\n"
  buf := pushUtf8 buf "(step @p2 false :rule contra :premises (@p1 @p0))\n"
  return buf

/-- Generate a deterministic `nCmds`-command synthetic CPC proof exercising `@t` DAG let-chains
and `refl`/`contra` steps ending in `false` (for even `nCmds >= 10`). -/
private meta def genSyntheticScaleBytes (nCmds : Nat) : ByteArray := Id.run do
  let nPairs := (nCmds - 4) / 2
  let mut buf := ByteArray.emptyWithCapacity (nCmds * 56 + 256)
  buf := pushUtf8 buf "(declare-const x0 Int)\n"
  buf := pushUtf8 buf "(declare-const y0 Int)\n"
  buf := pushUtf8 buf "(define @t0 () (+ x0 y0))\n"
  for i in [1:nPairs] do
    buf := pushUtf8 buf s!"(define @t{i} () (+ @t{i - 1} 1))\n"
  let lastT := nPairs - 1
  buf := pushUtf8 buf s!"(assume @a0 (not (= @t{lastT} @t{lastT})))\n"
  for i in [0:nPairs] do
    buf := pushUtf8 buf s!"(step @s{i} (= @t{i} @t{i}) :rule refl :args (@t{i}))\n"
  buf := pushUtf8 buf s!"(step @fin false :rule contra :premises (@s{lastT} @a0))\n"
  return buf

/-- Generate a `depth`-deep nested `assume-push`/`step-pop` synthetic proof (`2 * depth + 1`
commands) verifying `O(1)` C stack and amortized `O(1)` scope unwinding. -/
private meta def genSyntheticScopesBytes (depth : Nat) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (depth * 72 + 128)
  buf := pushUtf8 buf "(declare-const p Bool)\n"
  for i in [0:depth] do
    buf := pushUtf8 buf s!"(assume-push @push{i} p)\n"
  let mut prev := s!"@push{depth - 1}"
  for i in [0:depth] do
    let popName := s!"@pop{i}"
    buf := pushUtf8 buf s!"(step-pop {popName} :rule scope :premises ({prev}))\n"
    prev := popName
  return buf

private meta def benchBestNs (rounds : Nat) (bs : ByteArray) : IO (Nat × CompiledCpc1) := do
  let mut bestNs : Nat := 0
  let mut lastComp : CompiledCpc1 := default
  for round in [0:rounds] do
    let t0 ← IO.monoNanosNow
    let comp ←
      match compileCpcBytes bs .phase1Holes with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"synthetic compile failed: {e}")
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    if round == 0 || dt < bestNs then
      bestNs := dt
    lastComp := comp
  return (bestNs, lastComp)

private meta def runStage1CorpusChecks : IO Unit := do
  let cpcDir : System.FilePath := s!"{corpusRoot}/Cpc"
  let exDir : System.FilePath := s!"{corpusRoot}/examples"
  let rawFiles ← collectCpcFiles cpcDir
  let cpcFiles := rawFiles.qsort (fun a b => a.toString < b.toString)
  assertCond (cpcFiles.size == 352)
    s!"expected exactly 352 .cpc files under Cpc/, found {cpcFiles.size}"

  let mut compiledCount : Nat := 0
  let mut holeFreePhase1 : Nat := 0
  let mut holeFreeAllOpc : Nat := 0
  let mut totalCoveredSteps : Nat := 0
  let mut totalHoleSteps : Nat := 0
  let mut largeTrivNodes : Nat := 0
  let mut largeTrivHoles : Nat := 0
  let mut sawLargeTriv : Bool := false
  let mut diamond17Holes : Nat := 0
  let mut diamond17Depth : Nat := 0
  let mut sawDiamond17 : Bool := false

  for path in cpcFiles do
    let raw ← IO.FS.readBinFile path
    let pStr := path.toString

    -- 1. Phase-1 default holes mode + independent raw-byte `CPC1` validation
    let comp ←
      match compileCpcBytes raw .phase1Holes with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"phase1Holes failed on {pStr}: {e}")
    let v ←
      match validateCpc1Bytes comp.in0 comp.cert with
      | .ok summary => pure summary
      | .error e => throw (IO.userError s!"validateCpc1Bytes failed on {pStr}: {e}")
    assertCond (v.nLemmas == comp.stats.holeSteps)
      s!"{pStr}: PROB.n_lemmas ({v.nLemmas}) != holeSteps ({comp.stats.holeSteps})"

    compiledCount := compiledCount + 1
    totalCoveredSteps := totalCoveredSteps + comp.stats.coveredSteps
    totalHoleSteps := totalHoleSteps + comp.stats.holeSteps

    if comp.nLemmas == 0 then
      holeFreePhase1 := holeFreePhase1 + 1
      -- Every 0-hole Phase-1 proof must also succeed in `phase1Strict`
      match compileCpcBytes raw .phase1Strict with
      | .ok _ => pure ()
      | .error e => throw (IO.userError s!"phase1Strict unexpectedly failed on {pStr}: {e}")

    -- 2. Control-only holes mode (for PR 0.7 `Ref` skeleton) must also pass byte validation
    match compileCpcBytes raw .controlOnlyHoles with
    | .ok c0 =>
      match validateCpc1Bytes c0.in0 c0.cert with
      | .ok _ => pure ()
      | .error e => throw (IO.userError s!"controlOnlyHoles validate failed on {pStr}: {e}")
    | .error e => throw (IO.userError s!"controlOnlyHoles compile failed on {pStr}: {e}")

    -- 3. `strictNoHoles` mode: 351/352 pass hole-free, and the 1 `trust` proof is rejected
    match compileCpcBytes raw .strictNoHoles with
    | .ok cFull =>
      assertCond (cFull.nLemmas == 0) s!"{pStr}: strictNoHoles emitted {cFull.nLemmas} lemmas"
      match validateCpc1Bytes cFull.in0 cFull.cert with
      | .ok _ => holeFreeAllOpc := holeFreeAllOpc + 1
      | .error e => throw (IO.userError s!"strictNoHoles validate failed on {pStr}: {e}")
    | .error _ =>
      assertCond ((pStr.splitOn "nl_pow2-native-0.cpc").length > 1)
        s!"unexpected strictNoHoles rejection on non-trust file {pStr}"

    if (pStr.splitOn "tactic/accepted/bv_bvult-large-triv.cpc").length > 1 then
      sawLargeTriv := true
      largeTrivNodes := comp.totalNodes
      largeTrivHoles := comp.nLemmas

    if (pStr.splitOn "bv_core_bv_eq_diamond17.smtv1.cpc").length > 1 then
      sawDiamond17 := true
      diamond17Holes := comp.nLemmas
      diamond17Depth := comp.maxDepth

  assertCond (compiledCount == 352) s!"compiled {compiledCount}/352"
  assertCond (holeFreePhase1 == 58)
    s!"expected 58/352 Phase-1 hole-free proofs, got {holeFreePhase1}"
  assertCond (holeFreeAllOpc == 351)
    s!"expected 351/352 strictNoHoles proofs (all except trust), got {holeFreeAllOpc}"
  assertCond (totalCoveredSteps + totalHoleSteps == 9587 + 606 ||
              totalCoveredSteps + totalHoleSteps == 9587)
    s!"unexpected total rule steps: covered={totalCoveredSteps} holes={totalHoleSteps}"
  assertCond (totalHoleSteps == 1123)
    s!"expected 1123 Phase-1 hole steps (88.29% covered), got {totalHoleSteps}"
  assertCond sawLargeTriv "missing tactic/accepted/bv_bvult-large-triv.cpc"
  assertCond (largeTrivNodes ≤ 200)
    s!"bv_bvult-large-triv DAG node count {largeTrivNodes} > 200 budget"
  assertCond (largeTrivHoles == 1)
    s!"expected 1 hole on bv_bvult-large-triv, got {largeTrivHoles}"
  assertCond sawDiamond17 "missing bv_core_bv_eq_diamond17.smtv1.cpc"
  assertCond (diamond17Holes == 16 && diamond17Depth == 16)
    s!"diamond17 mismatch: holes={diamond17Holes} depth={diamond17Depth}"

  -- Also compile & validate all 9 `examples/*.cpc` proofs
  let rawEx ← collectCpcFiles exDir
  let exFiles := rawEx.qsort (fun a b => a.toString < b.toString)
  assertCond (exFiles.size == 9) s!"expected 9 examples/*.cpc files, found {exFiles.size}"
  for exPath in exFiles do
    let raw ← IO.FS.readBinFile exPath
    let comp ←
      match compileCpcBytes raw .phase1Holes with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"example compile failed on {exPath}: {e}")
    match validateCpc1Bytes comp.in0 comp.cert with
    | .ok _ => pure ()
    | .error e => throw (IO.userError s!"example validate failed on {exPath}: {e}")

  -- Synthetic `double 64` (2^64 unfolded AST nodes -> < 150 DAG nodes)
  let dbl64Bytes := genSyntheticDoubleBytes 64
  let dbl64 ←
    match compileCpcBytes dbl64Bytes .phase1Strict with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"double 64 failed: {e}")
  assertCond (dbl64.totalNodes ≤ 150) s!"double 64 node count {dbl64.totalNodes} > 150"
  match validateCpc1Bytes dbl64.in0 dbl64.cert with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"double 64 validate failed: {e}")

  -- Synthetic `scopes 2000` (2,000 nested `assume-push`/`step-pop` scopes)
  let scopes2kBytes := genSyntheticScopesBytes 2000
  let sc2k ←
    match compileCpcBytes scopes2kBytes .phase1Strict with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"scopes 2000 failed: {e}")
  assertCond (sc2k.maxDepth == 2000) s!"scopes 2000 maxDepth={sc2k.maxDepth}"
  match validateCpc1Bytes sc2k.in0 sc2k.cert with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"scopes 2000 validate failed: {e}")

  -- Synthetic linear-scaling gate: 1,000 -> 10,000 -> 100,000 commands
  let syn1k := genSyntheticScaleBytes 1000
  let syn10k := genSyntheticScaleBytes 10000
  let syn100k := genSyntheticScaleBytes 100000

  let (ns1k, c1k) ← benchBestNs 3 syn1k
  let (ns10k, c10k) ← benchBestNs 2 syn10k
  let (ns100k, c100k) ← benchBestNs 1 syn100k

  assertCond (c1k.nCommands == 1000 && c10k.nCommands == 10000 && c100k.nCommands == 100000)
    s!"synthetic command counts: {c1k.nCommands}, {c10k.nCommands}, {c100k.nCommands}"
  match validateCpc1Bytes c100k.in0 c100k.cert with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"100k validateCpc1Bytes failed: {e}")

  let t1kMs := (max ns1k 1).toFloat / 1000000.0
  let t10kMs := (max ns10k 1).toFloat / 1000000.0
  let t100kMs := (max ns100k 1).toFloat / 1000000.0
  let slope10kTo100k := Float.log (t100kMs / t10kMs) / Float.log 10.0
  let slope1kTo100k := Float.log (t100kMs / t1kMs) / Float.log 100.0
  assertCond (slope10kTo100k ≤ 1.10 && slope1kTo100k ≤ 1.10)
    s!"non-linear scaling: 1k={t1kMs}ms 10k={t10kMs}ms 100k={t100kMs}ms (slope={slope10kTo100k})"

  IO.println (s!"Stage1 CPC1 OK: {compiledCount}/352 corpus + {exFiles.size}/9 examples " ++
    s!"compiled & DagWf-validated; phase1HoleFree={holeFreePhase1}/352 " ++
    s!"covered={totalCoveredSteps} holes={totalHoleSteps}; " ++
    s!"bv_bvult-large-triv={largeTrivNodes} nodes; double64={dbl64.totalNodes} nodes; " ++
    s!"scale 1k={t1kMs}ms 10k={t10kMs}ms 100k={t100kMs}ms " ++
    s!"(slope10k_100k={slope10kTo100k}, slope1k_100k={slope1kTo100k})")

#eval show IO Unit from runStage1CorpusChecks

end LeanQbeTest.T.Cpc.Stage1CorpusTest
