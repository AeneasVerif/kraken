/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeNative
public import Bao1xBioNetlist.BioElab
public import Bao1xNetlist.JitCecCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
public import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
public import LeanQbe.T.Examples.Native.CecProc
public import Tier1.Host.None
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import Tier1.Host.None
meta import Bao1xNetlist.JitCecCore
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
meta import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
meta import LeanQbe.T.Examples.Native.CecProc

/-!
# Baochip-1x BIO Per-Module Verified JIT CEC Engine & `MetaM` Theorem Builder (`BioModuleCec`)

Reusable Tier-1 Layer L2 equivalence checking driver connecting S1's `BioElab` netlist lowering,
Tier-0 `BioAlign` specifications, and LeanQbe's kernel-verified `cec_check_bytes` (`cecUnit`):

1. **In-Process Verified CEC Runner (`VerifiedCecSession`):**
   - `.interp` (active default under `Tier1.Host.None`, `<= std3`): executes LeanQbe's
     kernel-verified `520`-function QBE-IR `FlatModule` (`cecInterpRealization`) via
     `interpFlatCallBA`.
   - `.nativeX64` (opt-in when `Tier1.Host.CecX64` is imported): loads a kernel-verified x86-64
     `CodeImage` (`cecRealX64.image`) into W^X `PROT_READ | PROT_EXEC` memory via
     `LeanQbe.Native.Code.load .x86_64`.
   Both dispatch `CEC2`/`CEH2` step miters to `cec_check_bytes` (`rc = 20` UNSAT, `rc = 10` SAT).
2. **64-Way Bit-Parallel Simulation, Polarity Inference & Counterexample Diagnostics:**
   - `inferFlopPolarities`: untrusted fixed-point polarity detector using transition-sample
     correlation (`nextGold ≠ Q_gold`) so hold-loop registers with QN-only flops (`pio_divider`,
     `regfifo3`, `picorv32_regs_bio3`) are resolved automatically before verified CEC.
   - `diagnoseMiterMismatch`: when a miter fails (`rc ≠ 20`), pinpoints the exact failing PO or
     flop bit (Gold Quartz path + Netlist regKey/port), Gold vs Impl values, and the exact PI +
     State counterexample assignment.
   - `findCexHints64`: synthesizes `CEH2` `CEX_PI` hints for negative-control mutant checks
     (`rc = 10`).
3. **End-to-End Per-Module Driver (`checkBioModuleEquiv`):**
   Lowers any named module from a parsed/classified BIO design, aligns PIs/POs/Flops (strict 1-to-1
   bijection), infers flop polarities, remaps Impl AIGER to Gold I/O, constructs the 1-step
   `CEC2` miter, and certifies `rc = 20` (or `rc = 10` on negative-control mutants).
4. **Zero-Gap `MetaM` Live Theorem Builder (`declareElabTraceEquivLive`):**
   Quotes a Gold-I/O-aligned `ElabNetlist` (requiring `blackboxes = []`) into the Lean environment,
   discharges `fastCheckElabWf`, `PackedPerm16k.checkPermBijective`, and `fastBuildStepMiterProb`
   in Lean's kernel, always declares the conditional `*_bv_traceEquiv_of_cecPost` (`<= std3`,
   `0` custom axioms), and closes it via:
   - `.nativeObs` (`Tier1.Host.CecX64` loaded): executes `LeanQbe.Attest.runExec` on `cecProc` and
     declares the unconditional `*_bv_traceEquiv` (`<= std3 + 1 _native_obs`).
   - `.std3VerifiedInterp` (`Tier1.Host.None`, `runInterpCheck = true`): validates `cecProc` and
     `cecInterpRealization` via `Std3Guard` and runs `cecInterpRealization` (`rc = 20`) at compile
     time.
   - `.std3CondNoCec` (`Tier1.Host.None`, `runInterpCheck = false`): validates `Std3Guard` only and
     reports conditional-only status without claiming compile-time CEC execution.
-/

set_option autoImplicit false

namespace Bao1xBioNetlist.BioModuleCec

open LeanQbe.Native
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.Hier
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioAlign
open Bao1xBioNetlist.BioElab

public section

/-! ## 1. Verified CEC Session (`cecUnit` FlatModule Interpreter + x86-64 JIT Ready) -/

/-- Loaded execution session for LeanQbe's kernel-verified `cec_check_bytes` (`cecUnit`):
- `.nativeX64`: W^X RX-mapped verified x86-64 machine code (`cecRealX64.image`)
- `.interp`: kernel-verified `520`-function QBE-IR `FlatModule` (`cecInterpRealization`) -/
inductive VerifiedCecSession where
  | nativeX64 (code : LeanQbe.Native.Code) (entry : Nat)
  | interp (fm : FlatModule) (fuel : Nat)

namespace VerifiedCecSession

/-- Load LeanQbe's kernel-verified `520`-function QBE-IR `FlatModule` (`cecInterpRealization`,
`<= std3`, arch-free, zero dependency on `Kissat.Build.Amd64`). -/
def loadInterp (fuel : Nat := 200000000) : IO VerifiedCecSession := do
  let some fm := decodeFlatModule cecInterpRealization.flatNat
    | throw <| IO.userError "VerifiedCecSession.loadInterp: decodeFlatModule failed"
  return .interp fm fuel

/-- Load a verified x86-64 `CodeImage` (e.g. `cecRealX64.image`) into W^X RX memory. -/
def loadNativeX64 (img : CodeImage) : IO VerifiedCecSession := do
  let some off := img.entry? "cec_check_bytes"
    | throw <| IO.userError "VerifiedCecSession.loadNativeX64: missing `cec_check_bytes` entry"
  let code ← LeanQbe.Native.Code.load .x86_64 img.text
  return .nativeX64 code off

/-- Human-readable label for the active verified CEC backend. -/
def backendName : VerifiedCecSession → String
  | .nativeX64 _ _ => "native-x64(cecRealX64)"
  | .interp _ _    => "verified-qbe-interp(cecInterpRealization)"

/-- Execute verified `cec_check_bytes` on raw `CEC2` problem bytes and `CEH2` hint bytes.
Returns `20` (UNSAT / equivalent), `10` (SAT / counterexample), or `0` (rejected / budget). -/
def checkCec2 (sess : VerifiedCecSession) (probBA hintsBA : ByteArray)
    (workCap : Nat := cecWorkCapKitten) : IO UInt64 := do
  match sess with
  | .nativeX64 code entry =>
    let bufs : Array Buf :=
      #[ { init := probBA, zeros := 0 }
       , { init := hintsBA, zeros := 0 }
       , { init := .empty, zeros := workCap } ]
    let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
    let res ← code.run entry bufs args #[]
    return res.rc
  | .interp fm fuel =>
    match interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap) #[probBA, hintsBA] fuel with
    | .ok rc _ => return rc
    | .outOfFuel =>
      throw <| IO.userError s!"VerifiedCecSession.checkCec2: interpreter out of fuel ({fuel})"
    | .ub =>
      throw <| IO.userError "VerifiedCecSession.checkCec2: interpreter hit UB"
    | .badAbi =>
      throw <| IO.userError "VerifiedCecSession.checkCec2: interpreter badAbi"

/-- Execute verified `cec_check_bytes` directly on a `CecProb`. -/
def checkProb (sess : VerifiedCecSession) (prob : CecProb)
    (hintsBA : ByteArray := .empty) (workCap : Nat := cecWorkCapKitten) : IO UInt64 :=
  sess.checkCec2 (encodeCecProbBA prob) hintsBA workCap

/-- Partition `prob`'s compare points `0 .. outsArr.size - 1` into COI-trimmed shards of size at
most `shardSize` (using `NativeWitnessEmit.trimCecProbShard`) and run up to `maxJobs` shards in
parallel via `IO.asTask`. Returns `(20, numShards)` iff every single shard returns `20` (UNSAT),
otherwise returns the first non-20 return code and failing shard index. -/
def checkProbSharded (sess : VerifiedCecSession) (prob : CecProb)
    (outsArr : Array (UInt32 × UInt32)) (shardSize : Nat := 4)
    (maxJobs : Nat := 6) (workCap : Nat := cecWorkCapKitten) :
    IO (UInt64 × Nat) := do
  let nOut := outsArr.size
  if nOut == 0 || shardSize == 0 || nOut ≤ shardSize then
    let rc ← sess.checkProb prob .empty workCap
    return (rc, 1)
  let mut shardBytes : Array ByteArray := #[]
  let mut pos := 0
  while pos < nOut do
    let hi := min (pos + shardSize) nOut
    let idxs := (Array.range (hi - pos)).map (pos + ·)
    let tw ← IO.ofExcept <| trimCecProbShard s!"sh_{shardBytes.size}" prob outsArr idxs
    shardBytes := shardBytes.push tw.subCec2BA
    pos := hi
  let nShards := shardBytes.size
  let batchSize := max 1 maxJobs
  let mut i := 0
  while i < nShards do
    let hi := min (i + batchSize) nShards
    let mut tasks : Array (Task (Except IO.Error UInt64)) := Array.mkEmpty (hi - i)
    for k in [i:hi] do
      let ba := shardBytes[k]!
      let t ← IO.asTask (sess.checkCec2 ba .empty workCap) Task.Priority.dedicated
      tasks := tasks.push t
    for idx in [0:tasks.size] do
      let rc ← IO.ofExcept tasks[idx]!.get
      if rc != 20 then
        return (rc, i + idx)
    i := hi
  return (20, nShards)

end VerifiedCecSession

private def bytesStartsWithAt (bytes : ByteArray) (pos : Nat) (pfx : ByteArray) : Bool := Id.run do
  if pos + pfx.size > bytes.size then return false
  for k in [0:pfx.size] do
    if bytes[pos + k]! != pfx[k]! then return false
  return true

private def isIdentByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

/-- Compiled single-pass `ByteArray` extractor isolating named `module <name> ... endmodule` blocks
directly from an already-loaded, SHA-256-verified `bytes` buffer (zero TOCTOU file re-open, zero
full-file line-list allocation, compiled native speed when invoked from `run_meta`). -/
def extractWantedModulesFromBytes (bytes : ByteArray) (wanted : List String) : String :=
  Id.run do
    let modPfx := "module ".toUTF8
    let endPfx := "endmodule".toUTF8
    let n := bytes.size
    let mut pos := 0
    let mut copying := false
    let mut blockStart := 0
    let mut chunks : Array String := #[]
    while pos < n do
      let lineStart := pos
      let mut lineEnd := pos
      while lineEnd < n && bytes[lineEnd]! != 10 do
        lineEnd := lineEnd + 1
      let nextPos := if lineEnd < n then lineEnd + 1 else n
      if !copying then
        if bytesStartsWithAt bytes lineStart modPfx then
          let nameStart := lineStart + modPfx.size
          let mut nameEnd := nameStart
          while nameEnd < lineEnd && isIdentByte bytes[nameEnd]! do
            nameEnd := nameEnd + 1
          let modNm := String.fromUTF8! (bytes.extract nameStart nameEnd)
          if wanted.contains modNm then
            copying := true
            blockStart := lineStart
      else
        if bytesStartsWithAt bytes lineStart endPfx then
          chunks := chunks.push (String.fromUTF8! (bytes.extract blockStart nextPos))
          copying := false
      pos := nextPos
    if copying then
      chunks := chunks.push (String.fromUTF8! (bytes.extract blockStart n))
    return String.join chunks.toList

/-! ## 2. 64-Way Bit-Parallel Simulation, Polarity Inference & CEX Diagnostics -/

private def nextRand64 (s : UInt64) : UInt64 :=
  let s1 := s ^^^ (s >>> 12)
  let s2 := s1 ^^^ (s1 <<< 25)
  s2 ^^^ (s2 >>> 27)

private def popcount64 (x : UInt64) : Nat := Id.run do
  let mut v := x
  let mut c := 0
  while v != 0 do
    v := v &&& (v - 1)
    c := c + 1
  return c

/-- Evaluate an `AigerSeq` simultaneously across 64 input/state vectors.
Returns `(nextLatchVals, outVals)`. -/
def evalAigerSeq64 (g : AigerSeq) (piVals latchVals : Array UInt64) :
    Array UInt64 × Array UInt64 := Id.run do
  let nI := g.I
  let nL := g.L
  let nA := g.ands.size
  let mut vals : Array UInt64 := Array.replicate (1 + nI + nL + nA) 0
  for i in [0:nI] do
    vals := vals.set! (1 + i) (piVals.getD i 0)
  for i in [0:nL] do
    vals := vals.set! (1 + nI + i) (latchVals.getD i 0)
  for k in [0:nA] do
    let (la, lb) := g.ands[k]!
    let va := vals.getD (la >>> 1).toNat 0
    let vb := vals.getD (lb >>> 1).toNat 0
    let ea := if (la &&& 1) == 1 then ~~~va else va
    let eb := if (lb &&& 1) == 1 then ~~~vb else vb
    vals := vals.set! (1 + nI + nL + k) (ea &&& eb)
  let evalLit (l : UInt32) : UInt64 :=
    let v := vals.getD (l >>> 1).toNat 0
    if (l &&& 1) == 1 then ~~~v else v
  let nextVals := g.latchNext.map evalLit
  let outVals := g.outs.map evalLit
  return (nextVals, outVals)

/-- Build `numBatches` diverse 64-way random/biased `(piVals, goldLatchVals)` simulation batches
respecting `piConsts`. Biased batches exercise reset, write-enable, and hold paths densely. -/
private def buildSimBatches (nI nL : Nat) (piConsts : List (Nat × Bool))
    (numBatches : Nat := 16) : Array (Array UInt64 × Array UInt64) := Id.run do
  let allOnes : UInt64 := 0xffffffffffffffff
  let constMap : Std.HashMap Nat Bool :=
    piConsts.foldl (fun m (k, b) => m.insert k b) {}
  let mut rng : UInt64 := 0x9e3779b97f4a7c15
  let mut batches : Array (Array UInt64 × Array UInt64) := Array.mkEmpty numBatches
  for b in [0:numBatches] do
    let mut pis : Array UInt64 := Array.mkEmpty nI
    for i in [0:nI] do
      match constMap.get? i with
      | some true  => pis := pis.push allOnes
      | some false => pis := pis.push 0
      | none =>
        rng := nextRand64 rng
        let w :=
          if b % 4 == 1 then rng ||| nextRand64 rng
          else if b % 4 == 2 then rng &&& nextRand64 rng
          else rng
        pis := pis.push w
    let mut sts : Array UInt64 := Array.mkEmpty nL
    for _ in [0:nL] do
      rng := nextRand64 rng
      let w :=
        if b == 3 then 0
        else if b == 7 then allOnes
        else rng
      sts := sts.push w
    batches := batches.push (pis, sts)
  return batches

/-- Untrusted fixed-point flop-polarity inference over 1,024 diverse simulation vectors.
Uses transition-sample correlation (`nextGold ≠ Q_gold`) so hold-loop registers with QN-only
flops (`pio_divider`, `regfifo3`, `picorv32_regs_bio3`) converge cleanly before verified JIT CEC.
Returns `(invArr, invertedCount, remainingMismatchBits)`. -/
def inferFlopPolarities (gGold gImpl : AigerSeq) (perm : Array Nat)
    (piConsts : List (Nat × Bool)) : Array Bool × Nat × Nat := Id.run do
  let nL := gImpl.L
  if nL == 0 then return (#[], 0, 0)
  let batches := buildSimBatches gGold.I gGold.L piConsts 16
  let goldEvals := batches.map fun (pis, sts) => evalAigerSeq64 gGold pis sts
  let mut inv : Array Bool := Array.replicate nL false
  let mut lastMismatches : Nat := nL + gGold.O
  for _ in [0:12] do
    let mut agreeChg : Array Nat := Array.replicate nL 0
    let mut disagreeChg : Array Nat := Array.replicate nL 0
    let mut agreeAll : Array Nat := Array.replicate nL 0
    let mut disagreeAll : Array Nat := Array.replicate nL 0
    let mut mismatchBits : Nat := 0
    let mut flopMis : Array Bool := Array.replicate nL false
    let mut poMis : Array Bool := Array.replicate gGold.O false
    for bIdx in [0:batches.size] do
      let (pis, gSts) := batches[bIdx]!
      let (gNext, gOuts) := goldEvals[bIdx]!
      let mut iSts : Array UInt64 := Array.mkEmpty nL
      for i in [0:nL] do
        let gIdx := perm.getD i 0
        let v := gSts.getD gIdx 0
        iSts := iSts.push (if inv[i]! then ~~~v else v)
      let (iNext, iOuts) := evalAigerSeq64 gImpl pis iSts
      for j in [0:gGold.O] do
        if (gOuts.getD j 0) != (iOuts.getD j 0) then
          poMis := poMis.set! j true
      for i in [0:nL] do
        let gIdx := perm.getD i 0
        let gq := gSts.getD gIdx 0
        let gn := gNext.getD gIdx 0
        let inx := iNext.getD i 0
        let expected := if inv[i]! then ~~~gn else gn
        if inx != expected then
          flopMis := flopMis.set! i true
        let chg := gn ^^^ gq
        let diffRaw := gn ^^^ inx
        let eqAll := popcount64 (~~~diffRaw)
        let neAll := 64 - eqAll
        agreeAll := agreeAll.set! i (agreeAll[i]! + eqAll)
        disagreeAll := disagreeAll.set! i (disagreeAll[i]! + neAll)
        if chg != 0 then
          let eqC := popcount64 (chg &&& (~~~diffRaw))
          let neC := popcount64 (chg &&& diffRaw)
          agreeChg := agreeChg.set! i (agreeChg[i]! + eqC)
          disagreeChg := disagreeChg.set! i (disagreeChg[i]! + neC)
    for m in poMis do if m then mismatchBits := mismatchBits + 1
    for m in flopMis do if m then mismatchBits := mismatchBits + 1
    lastMismatches := mismatchBits
    if mismatchBits == 0 then
      break
    let mut nextInv := inv
    let mut changed := false
    for i in [0:nL] do
      let ac := agreeChg[i]!
      let dc := disagreeChg[i]!
      let desired :=
        if ac + dc > 0 then
          if dc > ac then true
          else if ac > dc then false
          else inv[i]!
        else
          let aa := agreeAll[i]!
          let da := disagreeAll[i]!
          if da > aa then true else if aa > da then false else inv[i]!
      if desired != inv[i]! then
        nextInv := nextInv.set! i desired
        changed := true
    inv := nextInv
    if !changed then
      break
  let invCount := inv.foldl (fun c b => if b then c + 1 else c) 0
  return (inv, invCount, lastMismatches)

/-- Build a `RMap` from `(perm, inv, piConsts)` and verify strict 1-to-1 bijectivity. -/
def buildSignedRMap (perm : Array Nat) (inv : Array Bool)
    (piConsts : List (Nat × Bool)) : Except String RMap := do
  if perm.size != inv.size then
    .error s!"buildSignedRMap: perm.size={perm.size} != inv.size={inv.size}"
  let entries := Array.ofFn (n := perm.size) fun i =>
    RMapEntry.goldBit perm[i.val]! inv[i.val]!
  let rm : RMap := { entries := entries, piConsts := piConsts }
  let _ ← verifyBijectivePermRMap rm perm.size true
  .ok rm

/-- 64-way bit-parallel counterexample finder returning `CEH2` `CEX_PI` hint bytes (for
negative-control mutants or fast SAT confirmation). -/
def findCexHints64 (p : CecProb) (rounds : Nat := 32) : Option ByteArray := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let mut rng : UInt64 := 0x9e3779b97f4a7c15
  for round in [0:rounds] do
    let mut vals : Array UInt64 := Array.replicate (nPi + 1 + nG) 0
    for k in [0:nPi] do
      rng := nextRand64 rng
      let w : UInt64 :=
        if round % 4 == 1 then rng ||| nextRand64 rng
        else if round % 4 == 2 then rng &&& nextRand64 rng
        else rng
      vals := vals.set! (k + 1) w
    for i in [0:nG] do
      let (la, lb) := p.orig.nodes[i]!
      let va := vals.getD (la >>> 1).toNat 0
      let vb := vals.getD (lb >>> 1).toNat 0
      let ea := if (la &&& 1) == 1 then ~~~va else va
      let eb := if (lb &&& 1) == 1 then ~~~vb else vb
      vals := vals.set! (nPi + 1 + i) (ea &&& eb)
    let mut diff : UInt64 := 0
    for (l1, l2) in p.outs do
      let v1 := vals.getD (l1 >>> 1).toNat 0
      let v2 := vals.getD (l2 >>> 1).toNat 0
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      let e2 := if (l2 &&& 1) == 1 then ~~~v2 else v2
      diff := diff ||| (e1 ^^^ e2)
    if diff != 0 then
      let mut lane : Nat := 0
      for b in [0:64] do
        if ((diff >>> b.toUInt64) &&& 1) == 1 then
          lane := b
          break
      let nWords := (nPi + 31) / 32
      let mut piWords : Array UInt32 := Array.replicate nWords 0
      for k in [0:nPi] do
        let w := vals.getD (k + 1) 0
        if ((w >>> lane.toUInt64) &&& 1) == 1 then
          let wi := k / 32
          let bit := (1 : UInt32) <<< (k % 32).toUInt32
          piWords := piWords.set! wi (piWords[wi]! ||| bit)
      return some (ByteArray.mk (encodeCecHints [.cexPi piWords]).toArray)
  return none

/-- Detailed human-readable counterexample diagnosis when a miter disagrees under simulation.
Identifies the exact failing PO or flop bit (Gold path + Netlist regKey), Gold vs Impl values,
and active PI/State bits. -/
def diagnoseMiterMismatch (In State Out : QType) (gGold gImpl : AigerSeq)
    (rm : RMap) (flopRegKeys : Array String) : String := Id.run do
  let inLabels := goldBitLabels In
  let stLabels := goldBitLabels State
  let outLabels := goldBitLabels Out
  let batches := buildSimBatches gGold.I gGold.L rm.piConsts 32
  for (pis, gSts) in batches do
    let (gNext, gOuts) := evalAigerSeq64 gGold pis gSts
    let mut iSts : Array UInt64 := Array.mkEmpty gImpl.L
    for i in [0:gImpl.L] do
      match rm.entries.getD i .free with
      | .goldBit gIdx inv =>
        let v := gSts.getD gIdx 0
        iSts := iSts.push (if inv then ~~~v else v)
      | .constVal b => iSts := iSts.push (if b then 0xffffffffffffffff else 0)
      | .free => iSts := iSts.push 0
    let (iNext, iOuts) := evalAigerSeq64 gImpl pis iSts
    let mut badOuts : Array (Nat × UInt64) := #[]
    for j in [0:gGold.O] do
      let d := (gOuts.getD j 0) ^^^ (iOuts.getD j 0)
      if d != 0 then badOuts := badOuts.push (j, d)
    let mut badFlops : Array (Nat × Nat × Bool × UInt64) := #[]
    for i in [0:gImpl.L] do
      match rm.entries.getD i .free with
      | .goldBit gIdx inv =>
        let exp := if inv then ~~~(gNext.getD gIdx 0) else gNext.getD gIdx 0
        let d := exp ^^^ (iNext.getD i 0)
        if d != 0 then badFlops := badFlops.push (i, gIdx, inv, d)
      | _ => pure ()
    if !badOuts.isEmpty || !badFlops.isEmpty then
      let firstMask :=
        if !badOuts.isEmpty then badOuts[0]!.2 else badFlops[0]!.2.2.2
      let mut lane : Nat := 0
      for b in [0:64] do
        if ((firstMask >>> b.toUInt64) &&& 1) == 1 then lane := b; break
      let bitOf (w : UInt64) : Bool := ((w >>> lane.toUInt64) &&& 1) == 1
      let mut lines : Array String := #[]
      lines := lines.push
        s!"MISMATCH DETECTED: {badOuts.size} failing PO bit(s), {badFlops.size} failing flop bit(s)"
      for (j, _) in badOuts.extract 0 (min badOuts.size 12) do
        let gv := bitOf (gOuts.getD j 0)
        let iv := bitOf (iOuts.getD j 0)
        lines := lines.push
          s!"  PO[{j}] {outLabels.getD j "?"}: gold={gv} vs impl={iv}"
      for (i, gIdx, inv, _) in badFlops.extract 0 (min badFlops.size 12) do
        let gv := bitOf (gNext.getD gIdx 0)
        let ivRaw := bitOf (iNext.getD i 0)
        let ivLog := ivRaw ^^ inv
        lines := lines.push
          s!"  FLOP impl[{i}] `{flopRegKeys.getD i "?"}` ↔ gold[{gIdx}] `{stLabels.getD gIdx "?"}` \
(inv={inv}): goldNext={gv} vs implNextLogical={ivLog}"
      let mut setPis : Array String := #[]
      for k in [0:gGold.I] do
        if bitOf (pis.getD k 0) then
          setPis := setPis.push (inLabels.getD k s!"pi[{k}]")
      lines := lines.push s!"  CEX active PIs (=1): {setPis.extract 0 (min setPis.size 24)}"
      return "\n".intercalate lines.toList
  return "No random-simulation mismatch found in 2,048 vectors (SAT witness requires deeper solver)"

/-! ## 3. End-to-End Per-Module Verified JIT CEC Driver (`checkBioModuleEquiv`) -/

/-- Complete report from one per-module live verified JIT CEC run. -/
structure BioCecReport where
  moduleName    : String
  quartzName    : String
  flopCount     : Nat
  invFlopCount  : Nat
  mappedPoCount : Nat
  piConstCount  : Nat
  domains       : Array (String × String)
  goldAigNodes  : Nat
  implAigNodes  : Nat
  miterGates    : Nat
  miterOuts     : Nat
  cecRc         : UInt64
  elapsedMs     : Nat
  deriving Repr, Inhabited

/-- Run the complete Layer L2 per-module verified JIT CEC flow for `modName` against `qMod`:
1. Lower `modName` via S1's `BioElab.lowerBioSubmoduleFromDesign` (verifying `fastCheckElabWf`).
2. Compile `qMod` to Gold `AigerSeq` via `fastCompileQSeqToAigSeq`.
3. Align PIs (incl. multi-clock ticks & `piConsts`), POs, and Flops (`BioAlign.alignModule`).
4. Remap Impl `AigerSeq` to Gold I/O (`SiliconAlign.remapImplAigerToGoldIo`).
5. Infer signed flop polarities (`inferFlopPolarities`) and verify strict 1-to-1 `RMap` bijection.
6. Build exact 1-step `CEC2` miter (`NativeWitnessEmit.fastBuildStepMiterProb`).
7. Run LeanQbe's kernel-verified x86-64 `cecRealX64` (`cec_check_bytes`).
Fails with detailed CEX diagnostics if `rc ≠ expectedRc`. -/
def checkBioModuleEquiv {In State Out : QType}
    (sess : VerifiedCecSession)
    (rawDesign : VerilogDesign) (classified : Array NetModule)
    (modName : String) (harnessCfg : SubmoduleHarnessCfg)
    (qMod : QSeqModule In State Out) (spec : BioModuleAlignSpec)
    (expectSat : Bool := false) (workCap : Nat := cecWorkCapKitten)
    (shardSize : Nat := 4) (maxJobs : Nat := 6) :
    IO BioCecReport := do
  let t0 ← IO.monoNanosNow
  let low ← IO.ofExcept <| lowerBioSubmoduleFromDesign rawDesign classified modName harnessCfg
  let regKeys := disambiguateReportRegKeys low.report
  let some gGold := fastCompileQSeqToAigSeq qMod
    | throw <| IO.userError s!"[{modName}] fastCompileQSeqToAigSeq failed for `{qMod.name}`"
  let al ← IO.ofExcept <| alignModule In State Out spec low.elabBase low.domains
    low.multiClock low.piBitKeysMsb low.poBitKeysMsb regKeys
  let numTicks := if low.multiClock then low.domains.size else 0
  let gImpl ← IO.ofExcept <| remapImplAigerToGoldIo low.aigerSeq gGold.I gGold.O
    al.implPiToGoldPi al.goldPoToImplPo low.piBitKeysMsb numTicks
  let (invArr, invCnt, simMis) :=
    inferFlopPolarities gGold gImpl al.flopPerm al.goldPiConsts
  let rm ← IO.ofExcept <| buildSignedRMap al.flopPerm invArr al.goldPiConsts
  let (prob, outsArr, _) ← IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gGold gImpl rm
  if !expectSat && simMis > 0 then
    let diag := diagnoseMiterMismatch In State Out gGold gImpl rm regKeys
    throw <| IO.userError s!"[{modName}] simulation pre-check found mismatch before CEC:\n{diag}"
  let rc ←
    if expectSat then
      let hintsBA := (findCexHints64 prob).getD .empty
      sess.checkProb prob hintsBA workCap
    else
      let (rcS, _) ← sess.checkProbSharded prob outsArr shardSize maxJobs workCap
      pure rcS
  let t1 ← IO.monoNanosNow
  let wantRc : UInt64 := if expectSat then 10 else 20
  if rc != wantRc then
    let diag := diagnoseMiterMismatch In State Out gGold gImpl rm regKeys
    throw <| IO.userError
      s!"[{modName}] verified cec_check_bytes returned rc={rc} (expected {wantRc})!\n{diag}"
  let domDesc := (resolveDomainLabels low.elabBase low.piBitKeysMsb low.domains).map fun (c, p) =>
    (c, p.describe)
  return
    { moduleName := modName
    , quartzName := qMod.name
    , flopCount := low.flopCount
    , invFlopCount := invCnt
    , mappedPoCount := al.mappedPoCount
    , piConstCount := al.goldPiConsts.length
    , domains := domDesc
    , goldAigNodes := gGold.A
    , implAigNodes := gImpl.A
    , miterGates := prob.orig.nodes.size
    , miterOuts := prob.outs.length
    , cecRc := rc
    , elapsedMs := (t1 - t0) / 1000000 }

end

/-! ## 4. `MetaM` Expr Quoters & Zero-Gap Live `TraceEquiv` Theorem Builder -/

meta section

open Lean Lean.Meta

private def mkBoolExpr (b : Bool) : Lean.Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

private def mkNatRaw (n : Nat) : Lean.Expr := mkRawNatLit n

private def mkUInt32Expr (v : UInt32) : Lean.Expr :=
  mkApp (mkConst ``UInt32.ofNat) (mkRawNatLit v.toNat)

private def mkListExpr (elemTy : Lean.Expr) (elems : Array Lean.Expr) : Lean.Expr :=
  elems.foldr (fun hd tl => mkApp3 (mkConst ``List.cons [.zero]) elemTy hd tl)
    (mkApp (mkConst ``List.nil [.zero]) elemTy)

private def mkArrayExpr (elemTy : Lean.Expr) (elems : Array Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Array.mk [.zero]) elemTy (mkListExpr elemTy elems)

private def mkOptionExpr (elemTy : Lean.Expr) : Option Lean.Expr → Lean.Expr
  | none => mkApp (mkConst ``Option.none [.zero]) elemTy
  | some e => mkApp2 (mkConst ``Option.some [.zero]) elemTy e

private def mkNetSigExpr : NetSig → Lean.Expr
  | .const b => mkApp (mkConst ``NetSig.const) (mkBoolExpr b)
  | .net id => mkApp (mkConst ``NetSig.net) (mkNatRaw id)

private partial def mkCombNetExpr : CombNetExpr → Lean.Expr
  | .const b => mkApp (mkConst ``CombNetExpr.const) (mkBoolExpr b)
  | .net id => mkApp (mkConst ``CombNetExpr.net) (mkNatRaw id)
  | .not e => mkApp (mkConst ``CombNetExpr.not) (mkCombNetExpr e)
  | .and a b => mkApp2 (mkConst ``CombNetExpr.and) (mkCombNetExpr a) (mkCombNetExpr b)
  | .or a b => mkApp2 (mkConst ``CombNetExpr.or) (mkCombNetExpr a) (mkCombNetExpr b)
  | .xor a b => mkApp2 (mkConst ``CombNetExpr.xor) (mkCombNetExpr a) (mkCombNetExpr b)
  | .ite c t f =>
    mkApp3 (mkConst ``CombNetExpr.ite) (mkCombNetExpr c) (mkCombNetExpr t) (mkCombNetExpr f)

private def mkCombNetDriverExpr (d : CombNetDriver) : Lean.Expr :=
  mkApp2 (mkConst ``CombNetDriver.mk) (mkNatRaw d.outId) (mkCombNetExpr d.expr)

private def mkElabEnableExpr (e : ElabEnable) : Lean.Expr :=
  mkApp3 (mkConst ``ElabEnable.mk)
    (mkNetSigExpr e.enSig) (mkBoolExpr e.enActive)
    (mkOptionExpr (mkConst ``NetSig) (e.teSig?.map mkNetSigExpr))

private def mkResetKindExpr : ResetKind → Lean.Expr
  | .none => mkConst ``ResetKind.none
  | .async => mkConst ``ResetKind.async
  | .sync => mkConst ``ResetKind.sync

private def mkElabResetExpr (r : ElabReset) : Lean.Expr :=
  mkAppN (mkConst ``ElabReset.mk)
    #[ mkResetKindExpr r.kind
     , mkOptionExpr (mkConst ``NetSig) (r.sig?.map mkNetSigExpr)
     , mkBoolExpr r.active
     , mkBoolExpr r.resetVal
     , mkResetKindExpr r.setKind
     , mkOptionExpr (mkConst ``NetSig) (r.setSig?.map mkNetSigExpr)
     , mkBoolExpr r.setActive
     , mkBoolExpr r.setVal ]

private def mkClockPolExpr : ClockPolarity → Lean.Expr
  | .posedge => mkConst ``ClockPolarity.posedge
  | .negedge => mkConst ``ClockPolarity.negedge

private def mkElabFlopExpr (f : ElabFlop) : Lean.Expr :=
  mkAppN (mkConst ``ElabFlop.mk)
    #[ mkStrLit f.instName
     , mkNatRaw f.laneIdx
     , mkNatRaw f.qId
     , mkNetSigExpr f.dSig
     , mkListExpr (mkConst ``ElabEnable) (f.enConds.toArray.map mkElabEnableExpr)
     , mkElabResetExpr f.rst
     , mkNetSigExpr f.rootClock
     , mkClockPolExpr f.clkPol ]

/-- Quote a concrete `ElabNetlist` into a closed `Lean.Expr`, failing closed if any un-cut
`blackboxes` remain. -/
public def mkElabNetlistExpr (nl : ElabNetlist) : Except String Lean.Expr := do
  if !nl.blackboxes.isEmpty then
    .error s!"mkElabNetlistExpr: expected empty blackboxes, found {nl.blackboxes.length}"
  .ok <| mkAppN (mkConst ``ElabNetlist.mk)
    #[ mkNatRaw nl.numNets
     , mkArrayExpr (mkConst ``Nat) (nl.piIds.map mkNatRaw)
     , mkArrayExpr (mkConst ``NetSig) (nl.poSigs.map mkNetSigExpr)
     , mkArrayExpr (mkConst ``ElabFlop) (nl.flops.map mkElabFlopExpr)
     , mkListExpr (mkConst ``CombNetDriver) (nl.drivers.toArray.map mkCombNetDriverExpr)
     , mkApp (mkConst ``List.nil [.zero]) (mkConst ``BlackboxIface) ]

private def mkLatchResetExpr : LatchReset → Lean.Expr
  | .zero => mkConst ``LatchReset.zero
  | .one => mkConst ``LatchReset.one
  | .undef => mkConst ``LatchReset.undef

private def mkU32PairExpr (p : UInt32 × UInt32) : Lean.Expr :=
  mkAppN (mkConst ``Prod.mk [.zero, .zero])
    #[mkConst ``UInt32, mkConst ``UInt32, mkUInt32Expr p.1, mkUInt32Expr p.2]

private def mkU32PairTy : Lean.Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``UInt32) (mkConst ``UInt32)

/-- Quote a concrete `AigerSeq` into a closed `Lean.Expr`. -/
public def mkAigerSeqExpr (g : AigerSeq) : Lean.Expr :=
  mkAppN (mkConst ``AigerSeq.mk)
    #[ mkNatRaw g.I
     , mkNatRaw g.L
     , mkNatRaw g.O
     , mkNatRaw g.A
     , mkArrayExpr (mkConst ``UInt32) (g.latchNext.map mkUInt32Expr)
     , mkArrayExpr (mkConst ``LatchReset) (g.latchReset.map mkLatchResetExpr)
     , mkArrayExpr (mkConst ``UInt32) (g.outs.map mkUInt32Expr)
     , mkArrayExpr mkU32PairTy (g.ands.map mkU32PairExpr) ]

/-- Quote a concrete `CecProb` into a closed `Lean.Expr`. -/
public def mkCecProbExpr (p : CecProb) : Lean.Expr :=
  let aigE := mkApp2 (mkConst ``Aig.mk)
    (mkNatRaw p.orig.A)
    (mkArrayExpr mkU32PairTy (p.orig.nodes.map mkU32PairExpr))
  mkApp2 (mkConst ``CecProb.mk) aigE
    (mkListExpr mkU32PairTy (p.outs.toArray.map mkU32PairExpr))

/-- Quote a `PackedPerm16k` into a closed `Lean.Expr`. -/
public def mkPackedPerm16kExpr (p : PackedPerm16k) : Lean.Expr :=
  mkAppN (mkConst ``PackedPerm16k.mk)
    #[ mkNatRaw p.c0, mkNatRaw p.c1, mkNatRaw p.c2, mkNatRaw p.c3
     , mkNatRaw p.c4, mkNatRaw p.c5, mkNatRaw p.c6, mkNatRaw p.c7 ]

/-- Pack an `Array Bool` inversion table into a single `Nat` bitmask (`mask.testBit i = arr[i]`).
-/
public def packInvMaskNat (inv : Array Bool) : Nat := Id.run do
  let mut m : Nat := 0
  for i in [0:inv.size] do
    if inv[i]! then m := m ||| (1 <<< i)
  return m

private def addDefChecked (nm : Name) (ty val : Lean.Expr) : MetaM Lean.Expr :=
  Core.withCurrHeartbeats do
    addDecl <| .defnDecl
      { name := nm, levelParams := [], type := ty, value := val
      , hints := .abbrev, safety := .safe }
    return mkConst nm

private def addThmChecked (nm : Name) (ty val : Lean.Expr) : MetaM Lean.Expr :=
  Core.withCurrHeartbeats do
    addDecl <| .thmDecl { name := nm, levelParams := [], type := ty, value := val }
    return mkConst nm

private initialize cachedCecFlatMod : IO.Ref (Option FlatModule) ← IO.mkRef none

private def getCachedCecFlatMod : IO FlatModule := do
  if let some fm ← cachedCecFlatMod.get then return fm
  let some fm := decodeFlatModule cecInterpRealization.flatNat
    | throw <| IO.userError "getCachedCecFlatMod: decodeFlatModule failed"
  cachedCecFlatMod.set (some fm)
  return fm

/-- Audit that `thmName` is safe and uses strictly `<= std3` (`0` custom/observation axioms). -/
public def auditStrictStd3 (thmName : Name) : MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? thmName | throwError "auditStrictStd3: missing theorem {thmName}"
  if ci.isUnsafe then throwError "auditStrictStd3: {thmName} is unsafe"
  let axs ← collectAxioms thmName
  for ax in axs do
    unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
      throwError "auditStrictStd3: {thmName} has non-std3 axiom {ax}"

/-- Honest outcome mode reported by `declareElabTraceEquivLive`. -/
public inductive CecThmMode where
  /-- Unconditional `*_bv_traceEquiv` closed via `runExec cecProc` (`<= std3 + 1 _native_obs`). -/
  | nativeObs
  /-- Conditional `*_bv_traceEquiv_of_cecPost` (`<= std3`) + compile-time verified
  `cecInterpRealization` (`rc = 20`). -/
  | std3VerifiedInterp
  /-- Conditional `*_bv_traceEquiv_of_cecPost` (`<= std3`) only (`runInterpCheck = false`, no
  compile-time CEC executed). -/
  | std3CondNoCec
  deriving Repr, DecidableEq, Inhabited

/-- Human-readable label for `CecThmMode` (never overclaims compile-time CEC execution). -/
public def CecThmMode.describe : CecThmMode → String
  | .nativeObs          => "native_obs"
  | .std3VerifiedInterp => "std3_cond+verified_interp"
  | .std3CondNoCec      => "std3_cond_no_cec"

/-- **Zero-Gap Live `MetaM` Theorem Builder (`declareElabTraceEquivLive`):**
Quotes a Gold-I/O-aligned `ElabNetlist` `nl` (failing closed if `!nl.blackboxes.isEmpty`) into the
Lean environment, discharges all five structural kernel proofs (`hg0`, `hnlWf`, `hg1`,
`hPerm : checkPermBijective`, `hp`) in Lean's kernel, and declares:
- Always: `<ns>.<pfx>_bv_traceEquiv_of_cecPost` (audited strictly `<= std3`, `0` custom axioms),
  equating `qMod` to `elabNetStep nl` under `PackedPerm16k.permFn hPerm` given `cecPost` at
  `rc = 20#64`.
- `.nativeObs` (when `Tier1.Host.CecX64` is loaded): executes `LeanQbe.Attest.runExec` on `cecProc`
  (`rc = 20#64`) and closes unconditional `<ns>.<pfx>_bv_traceEquiv` (`<= std3 + 1 _native_obs`).
- `.std3VerifiedInterp` (`Tier1.Host.None`, `runInterpCheck = true`): validates `cecProc` and
  `cecInterpRealization` via `Std3Guard`, verifies `rc = 20` at compile time via sharded
  `cecInterpRealization`, and returns `<ns>.<pfx>_bv_traceEquiv_of_cecPost`.
- `.std3CondNoCec` (`Tier1.Host.None`, `runInterpCheck = false`): validates `Std3Guard` only and
  returns `<ns>.<pfx>_bv_traceEquiv_of_cecPost` without claiming compile-time CEC execution. -/
public def declareElabTraceEquivLive {In State Out : QType}
    (ns : Name) (pfx : String)
    (inTyName stateTyName outTyName qModName qModWfName : Name)
    (qMod : QSeqModule In State Out)
    (nl : ElabNetlist) (rm : RMap)
    (workCap : Nat := cecWorkCapKitten)
    (shardSize : Nat := 4)
    (runInterpCheck : Bool := true) : MetaM (Name × CecThmMode) := do
  let nlExpr ← IO.ofExcept <| mkElabNetlistExpr nl
  let some g0 := fastCompileQSeqToAigSeq qMod
    | throwError "declareElabTraceEquivLive: fastCompileQSeqToAigSeq failed"
  let some g1 := fastElabToAigerSeq nl
    | throwError "declareElabTraceEquivLive: fastElabToAigerSeq failed"
  let (fwd, inv, invBits) ← IO.ofExcept <| PackedPerm16k.rmapToCheckedSignedPerm rm State.size
  let invMask := packInvMaskNat invBits
  let rmPacked := rmapOfPackedPerm State.size fwd invMask
  let (prob, outsArr, _) ← IO.ofExcept <|
    NativeWitnessEmit.fastBuildStepMiterProb g0 g1 rmPacked
  let probBA := encodeCecProbBA prob
  -- 1. Declare concrete circuit / permutation / miter definitions in the environment
  let nlC ← addDefChecked (ns ++ Name.mkSimple s!"{pfx}_elab")
    (mkConst ``ElabNetlist) nlExpr
  let g0C ← addDefChecked (ns ++ Name.mkSimple s!"{pfx}_gold")
    (mkConst ``AigerSeq) (mkAigerSeqExpr g0)
  let g1C ← addDefChecked (ns ++ Name.mkSimple s!"{pfx}_impl")
    (mkConst ``AigerSeq) (mkAigerSeqExpr g1)
  let fwdC ← addDefChecked (ns ++ Name.mkSimple s!"{pfx}_fwd")
    (mkConst ``PackedPerm16k) (mkPackedPerm16kExpr fwd)
  let invC ← addDefChecked (ns ++ Name.mkSimple s!"{pfx}_inv")
    (mkConst ``PackedPerm16k) (mkPackedPerm16kExpr inv)
  let maskC ← addDefChecked (ns ++ Name.mkSimple s!"{pfx}_invMask")
    (mkConst ``Nat) (mkNatRaw invMask)
  let probC ← addDefChecked (ns ++ Name.mkSimple s!"{pfx}_prob")
    (mkConst ``CecProb) (mkCecProbExpr prob)
  let inE := mkConst inTyName
  let stE := mkConst stateTyName
  let outE := mkConst outTyName
  let qModE := mkConst qModName
  let qModWfE := mkConst qModWfName
  let stSzE := mkApp (mkConst ``QType.size) stE
  -- 2. Discharge all structural side-conditions in Lean's kernel via `rfl`
  let mkBoolRefl (e : Lean.Expr) : Lean.Expr :=
    Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) e (mkConst ``Bool.true)
  let mkNatRefl (a b : Lean.Expr) : Lean.Expr :=
    Tier1.PostKit.mkDefEqRefl (mkConst ``Nat) a b
  let hg0C ← addThmChecked (ns ++ Name.mkSimple s!"{pfx}_gold_eq")
    (← mkEq (mkApp2 (mkConst ``checkAigSeqEq)
      (mkAppN (mkConst ``fastCompileQSeqToAigSeq) #[inE, stE, outE, qModE]) g0C)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp2 (mkConst ``checkAigSeqEq)
      (mkAppN (mkConst ``fastCompileQSeqToAigSeq) #[inE, stE, outE, qModE]) g0C))
  let hnlWfC ← addThmChecked (ns ++ Name.mkSimple s!"{pfx}_elab_wf")
    (← mkEq (mkApp (mkConst ``LeanQbe.T.Examples.Quartz.Backend.fastCheckElabWf) nlC)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp (mkConst ``LeanQbe.T.Examples.Quartz.Backend.fastCheckElabWf) nlC))
  let hg1C ← addThmChecked (ns ++ Name.mkSimple s!"{pfx}_impl_eq")
    (← mkEq (mkApp2 (mkConst ``checkAigSeqEq) (mkApp (mkConst ``fastElabToAigerSeq) nlC) g1C)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp2 (mkConst ``checkAigSeqEq) (mkApp (mkConst ``fastElabToAigerSeq) nlC) g1C))
  let hPermC ← addThmChecked (ns ++ Name.mkSimple s!"{pfx}_perm_ok")
    (← mkEq (mkApp3 (mkConst ``PackedPerm16k.checkPermBijective) stSzE fwdC invC)
      (mkConst ``Bool.true))
    (mkBoolRefl (mkApp3 (mkConst ``PackedPerm16k.checkPermBijective) stSzE fwdC invC))
  let rmE := mkApp3 (mkConst ``rmapOfPackedPerm) stSzE fwdC maskC
  let hpC ← addThmChecked (ns ++ Name.mkSimple s!"{pfx}_prob_eq")
    (← mkEq (mkApp2 (mkConst ``checkOptCecProbEq)
      (mkApp3 (mkConst ``LeanQbe.T.Examples.Quartz.Backend.fastBuildStepMiterProb) g0C g1C rmE)
      probC) (mkConst ``Bool.true))
    (mkBoolRefl (mkApp2 (mkConst ``checkOptCecProbEq)
      (mkApp3 (mkConst ``LeanQbe.T.Examples.Quartz.Backend.fastBuildStepMiterProb) g0C g1C rmE)
      probC))
  let hIn := mkNatRefl
    (mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``Nat)
      (mkApp (mkConst ``ElabNetlist.piIds) nlC))
    (mkApp (mkConst ``QType.size) inE)
  let hReg := mkNatRefl
    (mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``ElabFlop)
      (mkApp (mkConst ``ElabNetlist.flops) nlC))
    stSzE
  let hOut := mkNatRefl
    (mkApp2 (mkConst ``Array.size [.zero]) (mkConst ``NetSig)
      (mkApp (mkConst ``ElabNetlist.poSigs) nlC))
    (mkApp (mkConst ``QType.size) outE)
  -- 3. Always declare the kernel-checked `<= std3` (`0` custom axioms) conditional bridge theorem
  let partialPrf := mkAppN (mkConst ``quartzSeq_bvTraceEquiv_elabNetlist_of_cecPost)
    #[ inE, stE, outE, qModE, qModWfE, g0C, hg0C, nlC, hnlWfC, g1C, hg1C
     , hIn, hReg, hOut, fwdC, invC, hPermC, maskC, probC, hpC ]
  let condTy ← inferType partialPrf
  let condThmName := ns ++ Name.mkSimple s!"{pfx}_bv_traceEquiv_of_cecPost"
  let condC ← addThmChecked condThmName condTy partialPrf
  auditStrictStd3 condThmName
  -- 4. Close via native x86-64 `runExec cecProc` if registered; otherwise verify via
  --    `Std3Guard`-audited `cecInterpRealization` (`interpFlatCallBA`) at compile time
  let env := (← getEnv).setExporting false
  let procE := mkApp (mkConst ``cecProc) (mkNatLit workCap)
  let hasNative :=
    match LeanQbe.Native.hostArch? with
    | some .x86_64 =>
      (findNativeRealization? env ``cecUnit .x86_64).isSome
    | some .aarch64 =>
      (findNativeRealization? env ``cecUnit .aarch64).isSome
    | none => false
  if hasNative then
    let (res, hPost) ← LeanQbe.Attest.runExec procE #[probBA, .empty] {}
    unless res.rc == 20 do
      throwError "declareElabTraceEquivLive `{pfx}`: cecProc returned rc={res.rc} (expected 20)"
    let parts ← Tier1.PostKit.destructNativePost hPost 2
    let sb0E := parts.inSbs[0]!
    let sb1E := parts.inSbs[1]!
    let outsE := parts.outsE
    let encProbE := mkApp (mkConst ``encodeCecProbSized) probC
    let hsb0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) sb0E encProbE
    let prf := mkAppN condC #[sb0E, sb1E, outsE, hsb0, hPost]
    let thmTy ← inferType prf
    let thmName := ns ++ Name.mkSimple s!"{pfx}_bv_traceEquiv"
    let _ ← addThmChecked thmName thmTy prf
    JitCecCore.auditStd3PlusNativeObs [thmName] 1
    return (thmName, .nativeObs)
  else
    Core.withCurrHeartbeats <| LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``cecProc
    Core.withCurrHeartbeats <| LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``cecInterpRealization
    let s ← Core.withCurrHeartbeats <|
      LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfTypeIn default procE (mkConst ``NativeProc)
    let _ ← Core.withCurrHeartbeats <|
      LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfTypeIn s (mkConst ``cecInterpRealization)
        (mkApp (mkConst ``InterpRealization) (mkConst ``cecUnit))
    if runInterpCheck then
      let fm ← getCachedCecFlatMod
      let nOut := outsArr.size
      let step := if shardSize == 0 then max 1 nOut else shardSize
      let mut shardBAs : Array ByteArray := #[]
      let mut pos := 0
      while pos < nOut do
        let hi := min (pos + step) nOut
        let idxs := (Array.range (hi - pos)).map (pos + ·)
        let tw ← IO.ofExcept <| trimCecProbShard s!"sh_{shardBAs.size}" prob outsArr idxs
        shardBAs := shardBAs.push tw.subCec2BA
        pos := hi
      let mut i := 0
      while i < shardBAs.size do
        let hi := min (i + 6) shardBAs.size
        let mut tasks : Array (Task (Except IO.Error UInt64)) := Array.mkEmpty (hi - i)
        for k in [i:hi] do
          let ba := shardBAs[k]!
          let t ← IO.asTask (do
            let r := interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap) #[ba, .empty] 200000000
            match r with
            | .ok rc _ => return rc
            | .outOfFuel => throw <| IO.userError "cecInterpRealization out of fuel"
            | .ub => throw <| IO.userError "cecInterpRealization hit UB"
            | .badAbi => throw <| IO.userError "cecInterpRealization badAbi")
            Task.Priority.dedicated
          tasks := tasks.push t
        for t in tasks do
          let rc ← IO.ofExcept t.get
          unless rc == 20 do
            throwError
              "declareElabTraceEquivLive `{pfx}`: verified cecInterpRealization returned rc={rc} \
(expected 20)"
        i := hi
      return (condThmName, .std3VerifiedInterp)
    else
      return (condThmName, .std3CondNoCec)

end

end Bao1xBioNetlist.BioModuleCec
