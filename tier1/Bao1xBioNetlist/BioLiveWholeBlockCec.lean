/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Std.Data.HashMap
import LeanQbeNative
import Tier1.Host.CecX64
import Tier1.Host.AriscaCheckX64
import Bao1xBioNetlist.BioElab
import LeanQbe.T.Amd64.Examples.NativeCec
import LeanQbe.T.Amd64.Examples.NativeShardCover
import LeanQbe.T.Amd64.Examples.NativeMulCut
import LeanQbe.T.Amd64.Examples.NativeAriscaCheck
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.Seq.Aiger
import LeanQbe.T.Examples.Cec.Seq.AigerEncode
import LeanQbe.T.Examples.Cec.Seq.AigToBvp1
import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign

/-!
# Baochip-1x BIO Wave-3 Whole-Block Live Native x86-64 JIT CEC Runner (`bio_live_whole_block_cec`)

Opt-in fail-closed Tier-1 IO executable (NOT in `defaultTargets` of `tier1/lakefile.toml`; checks
return codes in `IO` and declares no Lean theorem — see `BioLiveWholeBlock.lean` for the
kernel-verified ground theorems) checking whole-block equivalence across **ALL `47 / 47` shards**
(`11,849` FFs + `1,297` POs = `13,146` miter outputs) + **`135 / 135` `peri_axi2ahb` functional
tie-offs** via LeanQbe's verified x86-64 machine-code images (`NativeCec.cecImg`,
`NativeShardCover.shardCoverImg`, `NativeMulCut.mulCutImg`, `NativeAriscaCheck.ariscaImg`) loaded
in-process into W^X `PROT_READ | PROT_EXEC` memory:

1. Fail-closed SHA-256 verification + elaboration of
   `$BAOCHIP_BIO_NETLIST_DIR/bio_netlist_redacted.v` via S0's `BioNetlistLocate` & S1's `BioElab`.
2. `11,849 / 11,849` bijective `RMap` (`PackedPerm16k.checkPermBijective 11849 = true`), `1,039`-PI
   (`3` DFT/BIST zero ties `test_se`/`cmatpg`/`cmbist`, `sramtrm[2:0]` unconstrained) & `1,297`-PO
   alignments, and `135 / 135` structural `peri_axi2ahb` tie-off verification.
3. Whole-block `W2AG` lowering of `qBioBdmaSiliconWrap` (`59` modular fns) + `47`-shard miter build.
4. Verified native x86-64 `NativeShardCover.shardCoverImg`: `check_mask_cover` (`rc = 1`,
   `13,146 / 13,146` covered) and `check_trim_witness` (`rc = 1`, `47 / 47` shards).
5. Verified native x86-64 `NativeCec.cecImg` (`cec_check_bytes`, `128 MiB` workspace per worker):
   - **`46 / 46` non-mul whole-block shards** (`36` FF + `10` PO = `12,890` outs): **`rc = 20`**.
   - **`po_bridge_tieoffs_135`** (`135` functional `peri_axi2ahb` tie-offs): **`rc = 20`**.
   - **Live negative-control mutant** (`mut_po_irq0` flipping `irq[0]` with `CEH2` hint): `rc = 10`.
6. Verified native x86-64 Shard 47 (`mul_rd_ff_256`, `4 × 64 = 256` multiplier `rd` flops):
   - `NativeMulCut.mulCutImg` (`mul_cut_check` × `2` + `mul_cut_link_check` `MCL1` × `1`): `rc = 1`.
   - `NativeCec.cecImg` (`mul_rd_ff_256` shell, `256` outs): **`rc = 20`** (UNSAT).
   - `NativeAriscaCheck.ariscaImg` (`arisca_check_bytes`, `spec = 1`, `64 MiB` workspace) on all
     `4` whole-block Gold + `4` Impl `33×33→64` lanes: **`rc = 20`** (CERTIFIED).
-/

set_option autoImplicit false

open LeanQbe.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigToBvp1
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
open LeanQbe.T.Amd64.Examples.NativeCec
open LeanQbe.T.Amd64.Examples.NativeShardCover
open LeanQbe.T.Amd64.Examples.NativeMulCut
open LeanQbe.T.Amd64.Examples.NativeAriscaCheck
open Bao1xBioNetlist.BioElab

private def cecWorkCapWholeBlock : Nat := 0x8000000
private def maskCoverCapWholeBlock : Nat := 16384
private def ariscaWorkCapWholeBlock : Nat := 64 * 1024 * 1024

private def runCecX64 (code : Code) (entry : Nat) (probBA hintsBA : ByteArray)
    (workCap : Nat := cecWorkCapWholeBlock) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := probBA, zeros := 0 }
     , { init := hintsBA, zeros := 0 }
     , { init := .empty, zeros := workCap } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runTrimWitnessX64 (code : Code) (entry : Nat)
    (origBA subBA witBA : ByteArray) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := origBA, zeros := 0 }
     , { init := subBA, zeros := 0 }
     , { init := witBA, zeros := 0 } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runMaskCoverX64 (code : Code) (entry : Nat) (coverBA : ByteArray) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := coverBA, zeros := 0 }
     , { init := .empty, zeros := maskCoverCapWholeBlock } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runMulCutX64 (code : Code) (entry : Nat) (cutBA : ByteArray) : IO UInt64 := do
  let bufs : Array Buf := #[ { init := cutBA, zeros := 0 } ]
  let args : Array Arg := #[.ptr 0, .len 0]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runMulCutLinkX64 (code : Code) (entry : Nat)
    (cutsAndSubBA bvpLanesBA linkWitBA : ByteArray) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := cutsAndSubBA, zeros := 0 }
     , { init := bvpLanesBA, zeros := 0 }
     , { init := linkWitBA, zeros := 0 } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let res ← code.run entry bufs args #[]
  return res.rc

private def runAriscaX64 (code : Code) (entry : Nat) (aigBA artBA : ByteArray)
    (workCap : Nat := ariscaWorkCapWholeBlock) : IO UInt64 := do
  let bufs : Array Buf :=
    #[ { init := aigBA, zeros := 0 }
     , { init := artBA, zeros := 0 }
     , { init := .empty, zeros := workCap } ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let res ← code.run entry bufs args #[]
  return res.rc

private def peelIteWithElse (g : AigerSeq) (lit qLit : UInt32) : Option (UInt32 × UInt32) := do
  if (lit &&& 1) != 1 then none
  let base := g.I + g.L + 1
  let v := (lit >>> 1).toNat
  if v < base then none
  let (na, nb) := g.ands.getD (v - base) (0, 0)
  if (na &&& 1) != 1 || (nb &&& 1) != 1 then none
  let va := (na >>> 1).toNat; let vb := (nb >>> 1).toNat
  if va < base || vb < base then none
  let (a1, a2) := g.ands.getD (va - base) (0, 0)
  let (b1, b2) := g.ands.getD (vb - base) (0, 0)
  let matchPair (x1 x2 y1 y2 : UInt32) : Option (UInt32 × UInt32) :=
    match if x1 == qLit then some x2 else if x2 == qLit then some x1 else none with
    | none => none
    | some nc =>
      let c := nc ^^^ 1
      if y1 == c then some (c, y2) else if y2 == c then some (c, y1) else none
  matchPair a1 a2 b1 b2 <|> matchPair b1 b2 a1 a2

private partial def peelGoldEnableChain (g : AigerSeq) (lit qLit : UInt32)
    (acc : Array UInt32 := #[]) : Array UInt32 × UInt32 :=
  match peelIteWithElse g lit qLit with
  | some (c, t) => peelGoldEnableChain g t qLit (acc.push c)
  | none => (acc, lit)

private def buildBioGoldMulShellAndLanes (gGold : AigerSeq) (mulGoldIdxs : Array Nat) :
    Except String (AigerSeq × AigerSeq) := do
  let nCut := mulGoldIdxs.size
  if nCut != 256 then .error s!"expected 256 BIO mul_rd latches, got {nCut}"
  let mut enChains : Array (Array UInt32) := Array.mkEmpty nCut
  let mut dLits : Array UInt32 := Array.mkEmpty nCut
  for k in [0:nCut] do
    let gIdx := mulGoldIdxs[k]!
    let (ens, dLit) := peelGoldEnableChain gGold (gGold.latchNext.getD gIdx 0)
      (UInt32.ofNat (2 * (gGold.I + 1 + gIdx)))
    if ens.isEmpty then .error s!"failed to peel enable ITE on BIO mul_rd latch #{k}"
    enChains := enChains.push ens; dLits := dLits.push dLit
  let newI := gGold.I + nCut
  let shiftLit (l : UInt32) : UInt32 :=
    let v := (l >>> 1).toNat
    if v ≤ gGold.I then l else UInt32.ofNat (2 * (v + nCut)) ^^^ (l &&& 1)
  let mut newAnds : Array (UInt32 × UInt32) := gGold.ands.map fun (a, b) =>
    let a' := shiftLit a; let b' := shiftLit b; if a' ≤ b' then (a', b') else (b', a')
  let emitAnd (ands : Array (UInt32 × UInt32)) (a b : UInt32) :=
    if a == 0 || b == 0 || a == (b ^^^ 1) then (ands, (0 : UInt32))
    else if a == 1 then (ands, b)
    else if b == 1 || a == b then (ands, a)
    else
      let outLit := UInt32.ofNat (2 * (newI + gGold.L + 1 + ands.size))
      (ands.push (if a ≤ b then (a, b) else (b, a)), outLit)
  let emitIte (ands : Array (UInt32 × UInt32)) (c t f : UInt32) :=
    let (a1, ct) := emitAnd ands c t; let (a2, ncf) := emitAnd a1 (c ^^^ 1) f
    let (a3, nd) := emitAnd a2 (ct ^^^ 1) (ncf ^^^ 1); (a3, nd ^^^ 1)
  let mut newLatchNext := gGold.latchNext.map shiftLit
  for k in [0:nCut] do
    let gIdx := mulGoldIdxs[k]!; let qSh := UInt32.ofNat (2 * (newI + 1 + gIdx))
    let mut cur := UInt32.ofNat (2 * (gGold.I + k + 1)); let ens := enChains[k]!
    for idxRev in [0:ens.size] do
      let (ands', iteL) := emitIte newAnds (shiftLit ens[ens.size - 1 - idxRev]!) cur qSh
      newAnds := ands'; cur := iteL
    newLatchNext := newLatchNext.set! gIdx cur
  .ok ({ I := newI, L := gGold.L, O := gGold.O, A := newAnds.size
       , latchNext := newLatchNext, latchReset := gGold.latchReset
       , outs := gGold.outs.map shiftLit, ands := newAnds }
      , { gGold with O := nCut, outs := dLits })

private def buildBioImplMulShellAndLanes (lowered : LoweredBioModule) (gGoldI gGoldO : Nat)
    (implPiToGoldPi goldPoToImplPo : Array (Option Nat))
    (mulImplIdxs : Array Nat) (fullRMap : RMap) : Except String (AigerSeq × AigerSeq) := do
  let nCut := mulImplIdxs.size
  if nCut != 256 then .error s!"expected 256 BIO mul_rd impl flops, got {nCut}"
  let nl := lowered.elabNet; let baseNet := nl.numNets
  let mut newPiIds := nl.piIds; let mut newFlops := nl.flops
  let mut lanePoSigs : Array NetSig := Array.mkEmpty nCut; let mut shellPiMap := implPiToGoldPi
  for k in [0:nCut] do
    let u := mulImplIdxs[k]!
    match fullRMap.entries.getD u .free with
    | .goldBit _ false => pure ()
    | other => .error s!"unexpected BIO mul_rd RMap #{k}: {repr other}"
    let f := nl.flops[u]!
    lanePoSigs := lanePoSigs.push f.dSig
    newPiIds := newPiIds.push (baseNet + k)
    newFlops := newFlops.set! u { f with dSig := .net (baseNet + k) }
    shellPiMap := shellPiMap.push (some (gGoldI + k))
  let nlShell : ElabNetlist :=
    { nl with numNets := baseNet + nCut, piIds := newPiIds, flops := newFlops }
  if !SiliconAlign.fastCheckElabWf nlShell then .error "fastCheckElabWf failed on BIO nlShell"
  let some gShRaw := fastElabToAigerSeq nlShell | .error "fastElabToAigerSeq failed on BIO nlShell"
  let gSh ← remapImplAigerToGoldIo gShRaw (gGoldI + nCut) gGoldO shellPiMap goldPoToImplPo
    lowered.piBitKeysMsb lowered.domains.size
  let nlLanes : ElabNetlist := { nl with poSigs := lanePoSigs }
  if !SiliconAlign.fastCheckElabWf nlLanes then .error "fastCheckElabWf failed on BIO nlLanes"
  let some gLnRaw := fastElabToAigerSeq nlLanes | .error "fastElabToAigerSeq failed on BIO nlLanes"
  let gLn ← remapImplAigerToGoldIo gLnRaw gGoldI nCut implPiToGoldPi ((Array.range nCut).map some)
    lowered.piBitKeysMsb lowered.domains.size
  .ok (gSh, gLn)

private def remapPiLitLive (nI : Nat) (invPerm : Array Nat) (l : UInt32) : UInt32 :=
  let v := (l >>> 1).toNat
  if 1 ≤ v && v ≤ nI then
    UInt32.ofNat (2 * (invPerm.getD (v - 1) 0 + 1)) ^^^ (l &&& 1)
  else l

private def permuteAigPisLive (invPerm : Array Nat) (g : AigerSeq) : AigerSeq :=
  { I := g.I, L := 0, O := g.O, A := g.A
  , latchNext := #[], latchReset := #[]
  , outs := g.outs.map (remapPiLitLive g.I invPerm)
  , ands := g.ands.map fun (a, b) =>
      let a' := remapPiLitLive g.I invPerm a
      let b' := remapPiLitLive g.I invPerm b
      if a'.toNat ≤ b'.toNat then (a', b') else (b', a') }

private def evalCombU64 (g : AigerSeq) (piBits : Array Bool) : UInt64 := Id.run do
  let nI := g.I
  let mut vals : Array Bool := Array.replicate (nI + 1 + g.ands.size) false
  for i in [0:nI] do
    vals := vals.set! (i + 1) (piBits.getD i false)
  for idx in [0:g.ands.size] do
    let (a, b) := g.ands[idx]!
    let va := vals.getD (a >>> 1).toNat false ^^ ((a &&& 1) == 1)
    let vb := vals.getD (b >>> 1).toNat false ^^ ((b &&& 1) == 1)
    vals := vals.set! (nI + 1 + idx) (va && vb)
  let mut out : UInt64 := 0
  for j in [0:g.outs.size] do
    let l := g.outs[j]!
    if vals.getD (l >>> 1).toNat false ^^ ((l &&& 1) == 1) then
      out := out ||| ((1 : UInt64) <<< j.toUInt64)
  return out

private def findMul33PiPerm (g : AigerSeq) : Except String (Array Nat × Array Nat) := do
  if g.I != 66 || g.O != 64 then
    .error s!"findMul33PiPerm: expected 66->64, got {g.I}->{g.O}"
  let evalPair (i j : Nat) : UInt64 :=
    let bs := (Array.replicate 66 false).set! i true |>.set! j true
    evalCombU64 g bs
  let mut b0A? : Option Nat := none
  let mut b0B? : Option Nat := none
  for i in [0:66] do
    if b0A?.isSome then break
    for j in [i+1:66] do
      if evalPair i j == 1 then
        b0A? := some i; b0B? := some j; break
  let (some b0A, some b0B) := (b0A?, b0B?)
    | .error "findMul33PiPerm: could not locate bit-0 pair (product = 1)"
  let probeOp (unitPi : Nat) : Except String (Array Nat) := do
    let mut bits : Array Nat := Array.replicate 33 0
    let mut seen : Array Bool := Array.replicate 33 false
    for j in [0:66] do
      let v := evalPair unitPi j
      if v == 0xffffffff00000000 then
        bits := bits.set! 32 j; seen := seen.set! 32 true
      else if v != 0 && (v &&& (v - 1)) == 0 then
        let mut pos := 0
        for k in [0:32] do
          if v == ((1 : UInt64) <<< k.toUInt64) then pos := k; break
        if v == ((1 : UInt64) <<< pos.toUInt64) then
          bits := bits.set! pos j; seen := seen.set! pos true
    unless seen.all id do .error "findMul33PiPerm: incomplete 33-bit operand probe"
    .ok bits
  let opA ← probeOp b0B
  let opB ← probeOp b0A
  let fwd := opA ++ opB
  let mut inv : Array Nat := Array.replicate 66 0
  let mut used : Array Bool := Array.replicate 66 false
  for c in [0:66] do
    let old := fwd[c]!
    if old >= 66 || used[old]! then .error "findMul33PiPerm: non-bijective PI permutation"
    used := used.set! old true
    inv := inv.set! old c
  .ok (fwd, inv)

private def resolveAriscaRunner : IO String := do
  if let some p ← IO.getEnv "BIO_ARISCA_RUNNER" then
    if !p.isEmpty then
      unless ← (System.FilePath.mk p).pathExists do
        throw <| IO.userError s!"bio_live_whole_block_cec: BIO_ARISCA_RUNNER=`{p}` does not exist"
      return p
  for cand in ([ "tools/arisca/arisca_runner", "../tools/arisca/arisca_runner"
               , "native/arisca_runner", "../native/arisca_runner" ] : List System.FilePath) do
    if ← cand.pathExists then return cand.toString
  let out ← IO.Process.output { cmd := "sh", args := #["-c", "command -v arisca_runner"] }
  let found := out.stdout.trimAscii.toString
  if out.exitCode == 0 && !found.isEmpty then return found
  throw <| IO.userError
    "bio_live_whole_block_cec: set BIO_ARISCA_RUNNER or BIO_MUL_CERT_DIR to check Shard 47"

private def resolveCertDir : IO System.FilePath := do
  if let some p ← IO.getEnv "BIO_MUL_CERT_DIR" then
    if !p.isEmpty then return p
  let tmpBase := match ← IO.getEnv "TMPDIR" with
    | some t => if t.isEmpty then "/tmp" else t
    | none => "/tmp"
  return (System.FilePath.mk tmpBase) / "bio_w3_wholeblock_mul_certs"

private def ensureScratchSpec1Cert (certDir : System.FilePath) (tag : String) (cone : AigerSeq) :
    IO (ByteArray × ByteArray) := do
  IO.FS.createDirAll certDir
  let aigBA := ByteArray.mk (encodeAigerSeq cone).toArray
  let aigPath := certDir / s!"{tag}.aig"
  let artPath := certDir / s!"{tag}_s1.art"
  let mut needGen := !(← artPath.pathExists)
  if !needGen then
    if ← aigPath.pathExists then
      let prev ← IO.FS.readBinFile aigPath
      if prev != aigBA then needGen := true
    else needGen := true
  if needGen then
    IO.FS.writeBinFile aigPath aigBA
    let runner ← resolveAriscaRunner
    let out ← IO.Process.output
      { cmd := runner
      , args := #["--aig", aigPath.toString, "--spec", "1", "--art-out", artPath.toString] }
    unless out.exitCode == 0 do
      throw <| IO.userError s!"arisca_runner failed on {tag} (rc={out.exitCode}): {out.stderr}"
  let artBA ← IO.FS.readBinFile artPath
  return (aigBA, artBA)

private def wordsToByteArrayLE (ws : List Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4 * ws.length)
  for w in ws do
    out := out.push (UInt8.ofNat (w &&& 0xFF))
    out := out.push (UInt8.ofNat ((w >>> 8) &&& 0xFF))
    out := out.push (UInt8.ofNat ((w >>> 16) &&& 0xFF))
    out := out.push (UInt8.ofNat ((w >>> 24) &&& 0xFF))
  return out

private def nextRand64 (s : UInt64) : UInt64 :=
  s * 6364136223846793005 + 1442695040888963407

/-- Fast 64-way bit-parallel `CEH2` `CEX_PI` hint finder for negative-control mutant check. -/
private def findMutantCexHints64 (p : CecProb) : Option ByteArray := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let total := nPi + 1 + nG
  let mut vals : Array UInt64 := Array.replicate total 0
  let mut rng : UInt64 := 0x9e3779b97f4a7c15
  for round in [0:32] do
    vals := vals.set! 0 0
    for k in [0:nPi] do
      rng := nextRand64 rng
      let w : UInt64 :=
        if round == 0 then rng ||| nextRand64 rng
        else if round == 1 then rng &&& nextRand64 rng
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
        if ((diff >>> b.toUInt64) &&& 1) == 1 then lane := b; break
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

private def parseJobsArg : List String → Nat
  | "--jobs" :: n :: _ => max 1 (min 8 (n.toNat?.getD 4))
  | _ :: rest => parseJobsArg rest
  | [] => 4

/-- Keep only the `3` DFT/BIST functional zero ties (`cmbist=1031`, `cmatpg=1032`, `test_se=1038`),
leaving disconnected `sramtrm[2:0]` (`1028..1030`) unconstrained. -/
private def filterFunctionalZeroTies (piConsts : List (Nat × Bool)) : List (Nat × Bool) :=
  piConsts.filter fun (k, _) => k == 1031 || k == 1032 || k == 1038

public def main (args : List String) : IO UInt32 := do
  let tStart ← IO.monoMsNow
  let maxJobs := parseJobsArg args
  let runMul47 := !args.contains "--skip-mul47"
  IO.println "=== Baochip-1x BIO Whole-Block Live Native x86-64 JIT CEC Runner (47/47) ==="
  -- 1. Load verified x86-64 JIT images into W^X RX memory
  let tImg0 ← IO.monoMsNow
  let some cecEntry := cecImg.entry? "cec_check_bytes"
    | throw <| IO.userError "cecImg missing `cec_check_bytes`"
  let cecCode ← Code.load .x86_64 cecImg.text
  let some trimEntry := shardCoverImg.entry? "check_trim_witness"
    | throw <| IO.userError "shardCoverImg missing `check_trim_witness`"
  let some covEntry := shardCoverImg.entry? "check_mask_cover"
    | throw <| IO.userError "shardCoverImg missing `check_mask_cover`"
  let scCode ← Code.load .x86_64 shardCoverImg.text
  let some cutEntry := mulCutImg.entry? "mul_cut_check"
    | throw <| IO.userError "mulCutImg missing `mul_cut_check`"
  let some linkEntry := mulCutImg.entry? "mul_cut_link_check"
    | throw <| IO.userError "mulCutImg missing `mul_cut_link_check`"
  let mcCode ← Code.load .x86_64 mulCutImg.text
  let some arEntry := ariscaImg.entry? "arisca_check_bytes"
    | throw <| IO.userError "ariscaImg missing `arisca_check_bytes`"
  let arCode ← Code.load .x86_64 ariscaImg.text
  let tImg1 ← IO.monoMsNow
  IO.println <| s!"  Loaded x86-64 JIT images (cec={cecImg.text.size} B, " ++
    s!"sc={shardCoverImg.text.size} B, mc={mulCutImg.text.size} B, " ++
    s!"arisca={ariscaImg.text.size} B) in {tImg1 - tImg0} ms"
  -- 2. Elaborate real silicon netlist (fail-closed SHA-256)
  let tElab0 ← IO.monoMsNow
  let rawDesign ← loadAndParseBioNetlist true
  let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
  let some rawTop := rawDesign.findModule? bioTopModName
    | throw <| IO.userError s!"top module `{bioTopModName}` not found"
  let cfg := bioTopHarnessCfg rawTop true true false
  let lowered ← IO.ofExcept (lowerBioSubmoduleFromDesign rawDesign classified bioTopModName cfg)
  let tElab1 ← IO.monoMsNow
  IO.println <| s!"  Elaborated bio_netlist_redacted.v (sha=true) in " ++
    s!"{tElab1 - tElab0} ms: I={lowered.aigerSeq.I} L={lowered.aigerSeq.L} " ++
    s!"O={lowered.aigerSeq.O} A={lowered.aigerSeq.A}"
  -- 3. Bijective 11,849-FF RMap + PI/PO + 135 bridge tie-offs (3 DFT/BIST ties; sramtrm free)
  let (perm, rmBase) ← IO.ofExcept (buildBio11849RMap lowered.report)
  let (fwd, inv) ← IO.ofExcept (PackedPerm16k.rmapToCheckedPerm rmBase 11849)
  unless perm.size == 11849 && PackedPerm16k.checkPermBijective 11849 fwd inv do
    throw <| IO.userError "FAILED: PackedPerm16k.checkPermBijective 11849 failed"
  let piAl ← IO.ofExcept (buildBioPiAlignment lowered.elabBase lowered.domains lowered.piBitKeysMsb)
  let poAl ← IO.ofExcept (buildBioPoAlignment lowered.poBitKeysMsb)
  let (constTieCnt, dynTies) ←
    IO.ofExcept (verifyBridgeTieOffsAiger lowered.aigerSeq poAl.bridgeFuncTieOffs)
  if !poAl.unexpectedImplPos.isEmpty || poAl.mappedGoldPoCount != 1297 ||
      poAl.bridgeFuncTieOffs.size != 135 || poAl.excludedBridgeNonFuncCount != 31 then
    throw <| IO.userError "FAILED: PO / bridge tie-off alignment check failed"
  let funcTies := filterFunctionalZeroTies piAl.goldPiConsts
  if funcTies.length != 3 then
    throw <| IO.userError s!"FAILED: expected 3 DFT/BIST ties, got {funcTies.length}"
  IO.println <| s!"  Alignment OK: 11849/11849 FFs bijective, 1039 PIs " ++
    s!"(3 DFT/BIST ties, sramtrm free), 1297 POs, " ++
    s!"135/135 bridge tie-offs (constExact={constTieCnt}, dyn={dynTies.size})"
  let fullRMap := rmapOfPackedPerm 11849 fwd 0 funcTies
  let _ ← IO.ofExcept (verifyBijectivePermRMap fullRMap 11849 true)
  -- 4. Lower Gold qBioBdmaSiliconWrap via W2AG + remap Impl + trim 47 shards
  let tGold0 ← IO.monoMsNow
  let idPo := Array.range BioBdmaOut.qtype.size
  let (gGold, _) ← IO.ofExcept <|
    buildBaochipModWordToMiterWitnessBA bioBdmaModWordPkg
      BioBdmaSiliconWrapIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
      {} fullRMap idPo
  let gImpl ← IO.ofExcept <|
    remapImplAigerToGoldIo lowered.aigerSeq gGold.I gGold.O
      piAl.implPiToGoldPi poAl.goldPoToImplPo lowered.piBitKeysMsb lowered.domains.size
  let (nonMulShards, poShards, mulShard) ← IO.ofExcept (buildBioWave3CecShards fullRMap)
  let all47 := nonMulShards ++ poShards ++ #[mulShard]
  let bundle ← IO.ofExcept (buildFullMiterAndTrimShards gGold gImpl fullRMap all47)
  let tGold1 ← IO.monoMsNow
  if bundle.shards.size != 47 || bundle.nOrigOuts != 13146 ||
      bundle.totalCoverEntries != 13146 then
    throw <| IO.userError s!"FAILED: unexpected shard bundle counts"
  IO.println <| s!"  Gold W2AG (A={gGold.A}) + full miter (G={bundle.nOrigGates}, " ++
    s!"O={bundle.nOrigOuts}) + 47 shards built in {tGold1 - tGold0} ms"
  -- 5. Native x86-64 ShardCoverNative verification (1 maskCover + 47 trimWitness)
  let tSc0 ← IO.monoMsNow
  let covRc ← runMaskCoverX64 scCode covEntry bundle.coverBA
  if covRc != 1 then
    throw <| IO.userError s!"FAILED: x86-64 check_mask_cover returned rc={covRc} != 1"
  for tw in bundle.shards do
    let trRc ← runTrimWitnessX64 scCode trimEntry bundle.origCec2BA tw.subCec2BA tw.witBA
    if trRc != 1 then
      throw <| IO.userError s!"FAILED: x86-64 check_trim_witness `{tw.name}` rc={trRc} != 1"
  let tSc1 ← IO.monoMsNow
  IO.println <| s!"  x86-64 ShardCoverNative PASS: check_mask_cover=1 (13146/13146), " ++
    s!"check_trim_witness=1 (47/47) in {tSc1 - tSc0} ms"
  -- 6. Native x86-64 CEC on po_bridge_tieoffs_135
  let brTieProb ← IO.ofExcept <|
    buildBridgeTieOffCecProb lowered.aigerSeq poAl.bridgeFuncTieOffs
  let brTieOuts := brTieProb.outs.toArray
  let brTieTw ← IO.ofExcept <|
    trimCecProbShard "po_bridge_tieoffs_135" brTieProb brTieOuts (Array.range brTieOuts.size)
  let tBr0 ← IO.monoMsNow
  let brRc ← runCecX64 cecCode cecEntry brTieTw.subCec2BA .empty
  let tBr1 ← IO.monoMsNow
  if brRc != 20 then
    throw <| IO.userError s!"FAILED: x86-64 po_bridge_tieoffs_135 rc={brRc} != 20"
  IO.println <| s!"  [x86-64 CEC] po_bridge_tieoffs_135 (nOuts=135, coiGates={brTieTw.nGates}): " ++
    s!"rc=20 UNSAT in {tBr1 - tBr0} ms"
  -- 7. Native x86-64 CEC on ALL 46 non-mul whole-block shards
  let tCec0 ← IO.monoMsNow
  let nNonMul := 46
  let mut passed := 0
  let mut totalNonMulOuts := 0
  let mut slowestMs := 0
  let mut slowestNm := ""
  let mut batchStart := 0
  while batchStart < nNonMul do
    let hi := min (batchStart + maxJobs) nNonMul
    let mut tasks : Array (Nat × TrimShardWitness × Task (Except IO.Error (UInt64 × Nat))) := #[]
    for k in [batchStart:hi] do
      if h : k < bundle.shards.size then
        let tw := bundle.shards[k]'h
        let t ← IO.asTask (do
          let s0 ← IO.monoMsNow
          let rc ← runCecX64 cecCode cecEntry tw.subCec2BA .empty
          let s1 ← IO.monoMsNow
          return (rc, s1 - s0)) Task.Priority.dedicated
        tasks := tasks.push (k, tw, t)
    for (k, tw, t) in tasks do
      let (rc, dt) ← IO.ofExcept t.get
      if dt > slowestMs then slowestMs := dt; slowestNm := tw.name
      if rc != 20 then
        throw <| IO.userError s!"FAILED: shard [{k}] `{tw.name}` returned rc={rc} != 20!"
      passed := passed + 1
      totalNonMulOuts := totalNonMulOuts + tw.nOuts
    batchStart := hi
  let tCec1 ← IO.monoMsNow
  IO.println <| s!"  ALL {passed}/46 NON-MUL WHOLE-BLOCK SHARDS ({totalNonMulOuts} outputs) " ++
    s!"PASSED x86-64 CEC rc=20 UNSAT in {tCec1 - tCec0} ms " ++
    s!"(jobs={maxJobs}, slowest={slowestNm} {slowestMs} ms)"
  -- 8. Shard 47 (`mul_rd_ff_256`, 4x64=256 FFs): MulCut v2 + MCL1 + Shell CEC + ARiSCA x86-64!
  if runMul47 then
    let tMul0 ← IO.monoMsNow
    let mut mulGoldIdxs : Array Nat := Array.mkEmpty 256
    for c in [0:4] do
      let idxs ← IO.ofExcept <|
        selectPathRangeIndices BioBdmaState.qtype ["cores", toString c, "pcpi_mul", "rd"]
      mulGoldIdxs := mulGoldIdxs ++ idxs
    let mulImplIdxs ← IO.ofExcept <| goldLatchesToImplLatches fullRMap 11849 mulGoldIdxs
    let (gGoldShell, gGoldLanes) ← IO.ofExcept <| buildBioGoldMulShellAndLanes gGold mulGoldIdxs
    let (gImplShell, gImplLanes) ← IO.ofExcept <|
      buildBioImplMulShellAndLanes lowered gGold.I gGold.O
        piAl.implPiToGoldPi poAl.goldPoToImplPo mulImplIdxs fullRMap
    let some mul47Tw := bundle.shards[46]?
      | throw <| IO.userError "FAILED: missing shard 46 (mul_rd_ff_256)"
    let (pG, goldCutBA, pI, implCutBA) ← IO.ofExcept <|
      NativeWitnessEmit.buildMulCutWitnessOnSubProb gGold gImpl gGoldShell gGoldLanes
        gImplShell gImplLanes fullRMap mulImplIdxs mul47Tw.subProb
    let (shellOrigProb, shellOutsArr, shellLatchOutIdx) ←
      IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gGoldShell gImplShell fullRMap
    let shellOutIdxs := mulImplIdxs.filterMap fun u => shellLatchOutIdx.getD u none
    let shellTw ← IO.ofExcept <|
      trimCecProbShard "mul_rd_256_shell" shellOrigProb shellOutsArr shellOutIdxs
    let certDir ← resolveCertDir
    let mut bvpBatch : Array ByteArray := Array.mkEmpty 4
    let mut laneSlices : Array (Nat × Nat) := Array.mkEmpty 4
    let mut arPairs : Array (String × ByteArray × ByteArray) := Array.mkEmpty 8
    for c in [0:4] do
      let lo := 64 * c
      laneSlices := laneSlices.push (lo, 64)
      let lanePoIdxs := (Array.range 64).map (· + lo)
      let lSp ← IO.ofExcept <| slicePairCoiComb gGoldLanes gImplLanes fullRMap #[] lanePoIdxs
      if lSp.gGold.I != 66 || lSp.gImpl.I != 66 || lSp.gGold.O != 64 || lSp.gImpl.O != 64 then
        throw <| IO.userError <|
          s!"FAILED: mul lane {c} dims G=({lSp.gGold.I},{lSp.gGold.O}) " ++
          s!"I=({lSp.gImpl.I},{lSp.gImpl.O})"
      let some ws := encodeAigPairToBvp1 lSp.gGold lSp.gImpl
        | throw <| IO.userError s!"FAILED: encodeAigPairToBvp1 on mul lane {c}"
      bvpBatch := bvpBatch.push (wordsToByteArrayLE ws)
      let (_, invPerm) ← IO.ofExcept <| findMul33PiPerm lSp.gGold
      let gGoldCanon := permuteAigPisLive invPerm lSp.gGold
      let gImplCanon := permuteAigPisLive invPerm lSp.gImpl
      let (gAigBA, gArtBA) ← ensureScratchSpec1Cert certDir s!"wb_gold_mul{c}_p" gGoldCanon
      let (iAigBA, iArtBA) ← ensureScratchSpec1Cert certDir s!"wb_impl_mul{c}_p" gImplCanon
      arPairs := arPairs.push (s!"gold_mul{c}", gAigBA, gArtBA)
      arPairs := arPairs.push (s!"impl_mul{c}", iAigBA, iArtBA)
    let (cutsAndSubBA, bvpLanesBA, linkWitBA) ← IO.ofExcept <|
      NativeWitnessEmit.buildMulCutLinkWitness gGold gImpl gGoldLanes gImplLanes fullRMap
        mul47Tw shellTw pG pI goldCutBA implCutBA laneSlices bvpBatch
    let gCutRc ← runMulCutX64 mcCode cutEntry goldCutBA
    let iCutRc ← runMulCutX64 mcCode cutEntry implCutBA
    let lnkRc ← runMulCutLinkX64 mcCode linkEntry cutsAndSubBA bvpLanesBA linkWitBA
    let shRc ← runCecX64 cecCode cecEntry shellTw.subCec2BA .empty
    if gCutRc != 1 || iCutRc != 1 || lnkRc != 1 || shRc != 20 then
      throw <| IO.userError
        s!"FAILED Shard 47: gCut={gCutRc} iCut={iCutRc} mcl1={lnkRc} shell={shRc}"
    let mut arMs := 0
    for (lbl, aigBA, artBA) in arPairs do
      let a0 ← IO.monoMsNow
      let aRc ← runAriscaX64 arCode arEntry aigBA artBA
      let a1 ← IO.monoMsNow
      arMs := arMs + (a1 - a0)
      if aRc != 20 then
        throw <| IO.userError s!"FAILED Shard 47 ARiSCA `{lbl}`: rc={aRc} != 20"
    let tMul1 ← IO.monoMsNow
    IO.println <| s!"  [x86-64 SHARD 47] mul_rd_ff_256 (256 FFs, shellGates={shellTw.nGates}): " ++
      s!"mulCut=1/1, MCL1=1, shellCEC=20, ARiSCA=8/8 rc=20 ({arMs} ms) in {tMul1 - tMul0} ms!"
  -- 9. Live negative-control mutant on whole-block miter (flip irq[0] PO -> expect rc=10 SAT!)
  let tMut0 ← IO.monoMsNow
  let some irqIdx := (buildPathBitIndexMap BioBdmaOut.qtype).get? (["irq"], 0)
    | throw <| IO.userError "FAILED: missing irq[0] in BioBdmaOut"
  let gGoldMut : AigerSeq :=
    { gGold with outs := gGold.outs.set! irqIdx (gGold.outs.getD irqIdx 0 ^^^ 1) }
  let (mutProb, mutOutsArr, _) ← IO.ofExcept (fastBuildStepMiterProb gGoldMut gImpl fullRMap)
  let mutTw ← IO.ofExcept (trimCecProbShard "mut_po_irq0" mutProb mutOutsArr #[irqIdx])
  let some mutHints := findMutantCexHints64 mutTw.subProb
    | throw <| IO.userError "FAILED: could not find CEX hint for mut_po_irq0"
  let mutRc ← runCecX64 cecCode cecEntry mutTw.subCec2BA mutHints
  let tMut1 ← IO.monoMsNow
  if mutRc != 10 then
    throw <| IO.userError s!"FAILED: negative-control mutant mut_po_irq0 rc={mutRc} != 10!"
  IO.println <| s!"  [x86-64 MUT] mut_po_irq0 (coiGates={mutTw.nGates}): rc=10 SAT in " ++
    s!"{tMut1 - tMut0} ms (non-vacuity confirmed!)"
  let tEnd ← IO.monoMsNow
  let rssStr := match ← readPeakRssKb with
    | some kb => s!"{kb / 1024} MiB ({kb} KiB)" | none => "unknown"
  IO.println <| s!"=== ALL 47/47 SHARDS CHECKED (11,849 FFs + 1,297 POs = 13,146 outs) " ++
    s!"+ 135/135 bridge tie-offs rc=20, 47/47 ShardCover rc=1, mut rc=10 SAT | " ++
    s!"total={tEnd - tStart} ms, peak_rss={rssStr} ==="
  return 0
