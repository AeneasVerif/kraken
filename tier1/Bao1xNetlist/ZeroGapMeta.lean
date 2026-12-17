/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
public import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
public import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
public import Tier1.PostKit
public meta import Lean
public meta import LeanQbe.T.Native.Portable
public meta import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
public meta import LeanQbeAttest
public meta import Tier1.PostKit
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Examples.Cec.Ref.Wire
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
meta import LeanQbe.T.Examples.Cec.MulCutNative.Cert
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
meta import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
meta import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode

/-!
# Shared Tier-1 Zero-Gap `MetaM` & Runtime Silicon Helpers (`ZeroGapMeta`)

Arch-free, Kissat-proof-free shared utilities consolidated across `tier1/Bao1xNetlist/`
(`ZeroGapBridge`) and `tier1/Bao1xBioNetlist/` (`BioLiveWholeBlock`, `BioLiveWholeBlockCec`,
`BioMulAriscaLive`):
1. Pure `<= std3` `sha256HashProc` postcondition lifter (`sha256Digest_eq_of_runExecPost`) plus
   fast runtime helpers (`rdU32BA`, `wordsToByteArrayLE`, `packInvBitMask`, Gold/Impl multiplier
   enable-chain peeling & shell/lane splitters, `33×33→64` PI permutation prober, 64-way mutant
   `CEH2` hint finder, and fail-closed `arisca_runner` / scratch-cert helpers enforcing executable
   permissions and refusing paths inside git worktrees).
2. Shared `MetaM` `SizedBytes` slicing, `ModWordPkg` equality, COI shard/cover proof, MulCut
   framing, `MWW1`/`EMAP` boundary slice, `invBit` declaration, and SHA-256 attestation/transport
   helpers.
-/

set_option autoImplicit false

namespace Bao1xNetlist.ZeroGapMeta

open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign

/-! ## 1. Pure `<= std3` SHA-256 Lifter & Runtime Silicon Helpers -/

public section

/-- Lift a verified `sha256HashProc` execution postcondition directly into
`sha256Digest msgSb.toList = expected` (`<= std3`, zero kernel decoding of `msgSb`). -/
theorem sha256Digest_eq_of_runExecPost (msgSb outSb : SizedBytes) (rc : BitVec 64)
    (expected : List UInt8)
    (hPost : NativeProc.post sha256HashProc (sizedInputs #[msgSb])
      (NativeObs.mk rc (sizedOutputs #[outSb])))
    (hOut : outSb.toList = expected) :
    sha256Digest msgSb.toList = expected := by
  have hEq : (sizedOutputs #[outSb])[0]! = sha256Digest (sizedInputs #[msgSb])[0]! :=
    hPost.2.2.2
  have hO0 : (sizedOutputs #[outSb])[0]! = outSb.toList := by simp [sizedOutputs]
  have hI0 : (sizedInputs #[msgSb])[0]! = msgSb.toList := by simp [sizedInputs]
  rw [hO0, hI0] at hEq
  exact hEq.symm.trans hOut

/-- Read a little-endian 32-bit word from `ba` at byte offset `off`. -/
def rdU32BA (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8) |||
  ((ba.get! (off + 2)).toNat <<< 16) ||| ((ba.get! (off + 3)).toNat <<< 24)

/-- Pack a list of 32-bit words into a little-endian `ByteArray`. -/
def wordsToByteArrayLE (ws : List Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4 * ws.length)
  for w in ws do
    out := out.push (UInt8.ofNat (w &&& 0xFF))
    out := out.push (UInt8.ofNat ((w >>> 8) &&& 0xFF))
    out := out.push (UInt8.ofNat ((w >>> 16) &&& 0xFF))
    out := out.push (UInt8.ofNat ((w >>> 24) &&& 0xFF))
  return out

/-- Pack the inverted-flop bitmask of an `RMap` into a `Nat`. -/
def packInvBitMask (rm : RMap) : Nat := Id.run do
  let mut mask : Nat := 0
  for u in [0:rm.entries.size] do
    match rm.entries.getD u .free with
    | .goldBit _ true => mask := mask ||| (1 <<< u)
    | _ => pure ()
  return mask

/-- Peel one `ITE(c, t, qLit)` AIG pattern from `lit`, returning `(c, t)` when matched. -/
def peelIteWithElse (g : AigerSeq) (lit qLit : UInt32) : Option (UInt32 × UInt32) := do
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

/-- Peel a nested chain of `ITE(en_k, ..., qLit)` enable muxes on a Gold latch next-state lit. -/
partial def peelGoldEnableChain (g : AigerSeq) (lit qLit : UInt32)
    (acc : Array UInt32 := #[]) : Array UInt32 × UInt32 :=
  match peelIteWithElse g lit qLit with
  | some (c, t) => peelGoldEnableChain g t qLit (acc.push c)
  | none => (acc, lit)

/-- Split Gold `gGold` at `mulGoldIdxs` by peeling enable-mux chains into `(shell, lanes)`. -/
def buildGoldMulShellAndLanes (gGold : AigerSeq) (mulGoldIdxs : Array Nat)
    (expectedCut : Nat := 256) : Except String (AigerSeq × AigerSeq) := do
  let nCut := mulGoldIdxs.size
  if nCut != expectedCut then .error s!"expected {expectedCut} mul_rd latches, got {nCut}"
  let mut enChains : Array (Array UInt32) := Array.mkEmpty nCut
  let mut dLits : Array UInt32 := Array.mkEmpty nCut
  for k in [0:nCut] do
    let gIdx := mulGoldIdxs[k]!
    let (ens, dLit) := peelGoldEnableChain gGold (gGold.latchNext.getD gIdx 0)
      (UInt32.ofNat (2 * (gGold.I + 1 + gIdx)))
    if ens.isEmpty then .error s!"failed to peel enable ITE on mul_rd latch #{k}"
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

/-- Split elaborated `nl` at `mulImplIdxs` into `(gImplShell, gImplLanes)` using `remapImpl`. -/
def buildImplMulShellAndLanes (nl : ElabNetlist) (gGoldI gGoldO : Nat)
    (implPiToGoldPi goldPoToImplPo : Array (Option Nat))
    (mulImplIdxs : Array Nat) (fullRMap : RMap)
    (remapImpl : AigerSeq → Nat → Nat → Array (Option Nat) → Array (Option Nat) →
      Except String AigerSeq)
    (expectedCut : Nat := 256) : Except String (AigerSeq × AigerSeq) := do
  let nCut := mulImplIdxs.size
  if nCut != expectedCut then .error s!"expected {expectedCut} mul_rd impl flops, got {nCut}"
  let baseNet := nl.numNets
  let mut newPiIds := nl.piIds; let mut newFlops := nl.flops
  let mut lanePoSigs : Array NetSig := Array.mkEmpty nCut; let mut shellPiMap := implPiToGoldPi
  for k in [0:nCut] do
    let u := mulImplIdxs[k]!
    match fullRMap.entries.getD u .free with
    | .goldBit _ false => pure ()
    | other => .error s!"unexpected mul_rd RMap #{k}: {repr other}"
    let f := nl.flops[u]!
    lanePoSigs := lanePoSigs.push f.dSig
    newPiIds := newPiIds.push (baseNet + k)
    newFlops := newFlops.set! u { f with dSig := .net (baseNet + k) }
    shellPiMap := shellPiMap.push (some (gGoldI + k))
  let nlShell : ElabNetlist :=
    { nl with numNets := baseNet + nCut, piIds := newPiIds, flops := newFlops }
  if !SiliconAlign.fastCheckElabWf nlShell then .error "fastCheckElabWf failed on nlShell"
  let some gShRaw := fastElabToAigerSeq nlShell | .error "fastElabToAigerSeq failed on nlShell"
  let gSh ← remapImpl gShRaw (gGoldI + nCut) gGoldO shellPiMap goldPoToImplPo
  let nlLanes : ElabNetlist := { nl with poSigs := lanePoSigs }
  if !SiliconAlign.fastCheckElabWf nlLanes then .error "fastCheckElabWf failed on nlLanes"
  let some gLnRaw := fastElabToAigerSeq nlLanes | .error "fastElabToAigerSeq failed on nlLanes"
  let gLn ← remapImpl gLnRaw gGoldI nCut implPiToGoldPi ((Array.range nCut).map some)
  .ok (gSh, gLn)

/-- Evaluate a combinational (`L = 0`, `O ≤ 64`) AIG on `piBits`, packing outputs into `UInt64`. -/
def evalCombU64 (g : AigerSeq) (piBits : Array Bool) : UInt64 := Id.run do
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

/-- Probe a `66 → 64` signed `33×33→64` multiplier cone to recover its canonical `(fwd, inv)` PI
permutation (`a[0..32] ++ b[0..32]`). -/
def findMul33PiPerm (g : AigerSeq) : Except String (Array Nat × Array Nat) := do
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

/-- Fast 64-way bit-parallel `CEH2` `CEX_PI` hint finder for negative-control mutant checks. -/
def findMutantCexHints (p : CecProb) : Option ByteArray := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let total := nPi + 1 + nG
  let mut vals : Array UInt64 := Array.replicate total 0
  let mut rng : UInt64 := 0x9E3779B97F4A7C15
  let nextRand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
  for round in [0:32] do
    vals := vals.set! 0 0
    for k in [0:nPi] do
      rng := nextRand rng
      let w : UInt64 :=
        if round == 0 then rng ||| nextRand rng
        else if round == 1 then rng &&& nextRand rng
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

/-- Return `true` iff `p` is an existing regular file with executable permission (`test -f && -x`).
-/
def isExecutableFile (p : System.FilePath) : IO Bool := do
  unless ← p.pathExists do return false
  if ← p.isDir then return false
  let out ← IO.Process.output
    { cmd := "sh", args := #["-c", "test -f \"$1\" && test -x \"$1\"", "--", p.toString] }
  return out.exitCode == 0

private partial def deepestExistingAnc (p : System.FilePath) : IO System.FilePath := do
  if ← p.pathExists then IO.FS.realPath p
  else
    match p.parent with
    | some par => if par == p then pure p else deepestExistingAnc par
    | none => pure p

private partial def isInsideGitWorktreeAux (p : System.FilePath) : IO Bool := do
  if ← (p / ".git").pathExists then return true
  match p.parent with
  | some par => if par == p then return false else isInsideGitWorktreeAux par
  | none => return false

/-- Fail closed if `dir` (resolving symlinks via its deepest existing ancestor) lies inside any
git repository or git worktree (`.git` directory or file). -/
def ensureNotInsideGitWorktree (callerTag : String) (dir : System.FilePath) : IO Unit := do
  let abs ←
    if dir.isAbsolute then pure dir
    else pure ((← IO.currentDir) / dir)
  let resolved ← deepestExistingAnc abs
  if ← isInsideGitWorktreeAux resolved then
    throw <| IO.userError <|
      s!"{callerTag}: refusing scratch cert dir `{dir}` (resolved `{resolved}`) " ++
      "inside a git worktree; set BIO_MUL_CERT_DIR outside git"

/-- Resolve an executable `arisca_runner` binary portably (checking `test -f && test -x`, not just
existence): `BIO_ARISCA_RUNNER`, standard repo build locations, or `PATH`. -/
def resolveAriscaRunner (callerTag : String) : IO String := do
  if let some p ← IO.getEnv "BIO_ARISCA_RUNNER" then
    if !p.isEmpty then
      unless ← isExecutableFile (System.FilePath.mk p) do
        throw <| IO.userError
          s!"{callerTag}: BIO_ARISCA_RUNNER=`{p}` does not exist or is not executable"
      return p
  let stdCands : List System.FilePath :=
    [ "tools/arisca/arisca_runner", "../tools/arisca/arisca_runner"
    , "native/arisca_runner", "../native/arisca_runner"
    , "bench/arisca/arisca_runner", "../bench/arisca/arisca_runner" ]
  for cand in stdCands do
    if ← isExecutableFile cand then return cand.toString
  let out ← IO.Process.output { cmd := "sh", args := #["-c", "command -v arisca_runner"] }
  let found := out.stdout.trimAscii.toString
  if out.exitCode == 0 && !found.isEmpty then
    if ← isExecutableFile (System.FilePath.mk found) then return found
  throw <| IO.userError <|
    s!"{callerTag}: executable `arisca_runner` not found; set BIO_ARISCA_RUNNER, put it on PATH, "
    ++ "build under tools/arisca/ or native/, or pre-populate BIO_MUL_CERT_DIR."

/-- Resolve scratch ART v1.5 cert directory (`BIO_MUL_CERT_DIR`, else `$TMPDIR/<defaultSubdir>`,
fallback `/tmp/<defaultSubdir>`), refusing any path inside a git worktree. -/
def resolveCertDir (callerTag defaultSubdir : String) : IO System.FilePath := do
  let dir : System.FilePath ← do
    if let some p ← IO.getEnv "BIO_MUL_CERT_DIR" then
      if !p.isEmpty then pure (System.FilePath.mk p)
      else
        let tmpBase := match ← IO.getEnv "TMPDIR" with
          | some t => if t.isEmpty then "/tmp" else t
          | none => "/tmp"
        pure ((System.FilePath.mk tmpBase) / defaultSubdir)
    else
      let tmpBase := match ← IO.getEnv "TMPDIR" with
        | some t => if t.isEmpty then "/tmp" else t
        | none => "/tmp"
      pure ((System.FilePath.mk tmpBase) / defaultSubdir)
  ensureNotInsideGitWorktree callerTag dir
  return dir

/-- Locate or generate a scratch ART v1.5 (`spec = 1`) certificate for `cone` inside `certDir`
(strictly outside any git worktree). -/
def ensureScratchSpec1Cert (callerTag : String) (certDir : System.FilePath) (tag : String)
    (cone : AigerSeq) : IO (ByteArray × ByteArray) := do
  ensureNotInsideGitWorktree callerTag certDir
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
    let runner ← resolveAriscaRunner callerTag
    let out ← IO.Process.output
      { cmd := runner
      , args := #["--aig", aigPath.toString, "--spec", "1", "--art-out", artPath.toString] }
    unless out.exitCode == 0 do
      throw <| IO.userError
        s!"{callerTag}: arisca_runner failed on {tag} (rc={out.exitCode}): {out.stderr}"
  let artBA ← IO.FS.readBinFile artPath
  return (aigBA, artBA)

end

/-! ## 2. Shared `MetaM` `SizedBytes` Slice, Shard, MulCut & Boundary Helpers -/

meta section

open Lean Lean.Meta
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative

private def rdU32BAMeta (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8) |||
  ((ba.get! (off + 2)).toNat <<< 16) ||| ((ba.get! (off + 3)).toNat <<< 24)

/-- Per-shard runtime inputs needed to discharge `hAlign`, `hOrigIdxLen`, `hTrimPosts`, and
`hCoverPost` symbolically in `O(1)` per shard. -/
public structure LiveShardSplitData where
  subCec2BA : ByteArray
  origIdxBA : ByteArray
  outIdxsBA : ByteArray
  hTrimPost : Lean.Expr
  deriving Inhabited

public abbrev mkSbLit : ByteArray → Lean.Expr := Tier1.PostKit.mkSbLit
public abbrev mkDefEqRefl : Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl
public abbrev mkSbValidProof : Lean.Expr → Lean.Expr := Tier1.PostKit.mkSbValidProof
public abbrev buildListForallGen := Tier1.PostKit.buildListForallGen

/-- Add a declaration under a fresh heartbeat budget (`Core.withCurrHeartbeats`). -/
public def addDeclHB (d : Declaration) : MetaM Unit :=
  Core.withCurrHeartbeats <| addDecl d

/-- Factor a large proof term out as a top-level theorem declaration under a fresh heartbeat
budget so kernel WHNF memory stays bounded. -/
public def addCheckedThm (ns : Name) (tag : String) (val : Lean.Expr) : MetaM Lean.Expr :=
  Core.withCurrHeartbeats do
    let nm := ns ++ Name.mkSimple s!"_chk_{tag}"
    addDecl <| .thmDecl { name := nm, levelParams := [], type := ← inferType val, value := val }
    return mkConst nm

/-- Extract `(inSbs, outsE)` from a `NativeProc.post _ (sizedInputs #[...]) ⟨_, outsE⟩` proof. -/
public def destructNativePost (hPost : Lean.Expr) (nIns : Nat) :
    MetaM (Array Lean.Expr × Lean.Expr) := do
  let parts ← Tier1.PostKit.destructNativePost hPost nIns
  return (parts.inSbs, parts.outsE)

/-- Build `(listE, prfE)` proving `∀ sb ∈ listE, predName sb`. -/
public def buildListForallAttested (predName : Name) (packExprs prfExprs : Array Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) :=
  Tier1.PostKit.buildListForallGen (mkConst ``SizedBytes) packExprs prfExprs fun sbF =>
    pure (mkApp (mkConst predName) sbF)

/-- Kernel proof of `Nat.blt (8 * sb.len) 4294967296 = true`. -/
public def mkBltLen (sbE : Lean.Expr) : Lean.Expr :=
  mkDefEqRefl (mkConst ``Bool)
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) sbE))
      (mkNatLit 4294967296))
    (mkConst ``Bool.true)

/-- Kernel proof of `bs.all (fun b => Nat.blt (8 * b.len) 4294967296) = true`. -/
public def mkAllBltLen (bsE : Lean.Expr) : Lean.Expr :=
  let sbTy := mkConst ``SizedBytes
  let lam := mkLambda `b .default sbTy
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) (mkBVar 0)))
      (mkNatLit 4294967296))
  mkDefEqRefl (mkConst ``Bool)
    (mkApp3 (mkConst ``List.all [.zero]) sbTy bsE lam) (mkConst ``Bool.true)

/-- Kernel proof of `sbConcat a b = full` via `sbConcat_eq_of_fast`. -/
public def mkSbConcatEq (a b full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat_eq_of_fast)
    #[a, b, full, mkBltLen a,
      mkDefEqRefl (mkConst ``SizedBytes) (mkApp2 (mkConst ``sbConcatFast) a b) full]

/-- Kernel proof of `sbConcat a (sbConcat b c) = full` via `sbConcat3_eq_of_fast`. -/
public def mkSbConcat3Eq (a b c full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat3_eq_of_fast)
    #[a, b, c, full, mkBltLen a, mkBltLen b,
      mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``sbConcatFast) a (mkApp2 (mkConst ``sbConcatFast) b c)) full]

/-- Kernel proof of `sbConcatList bsE = full` via `sbConcatList_eq_of_fast`. -/
public def mkSbConcatListEq (bsE full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcatList_eq_of_fast)
    #[bsE, full, mkAllBltLen bsE,
      mkDefEqRefl (mkConst ``SizedBytes) (mkApp (mkConst ``sbConcatListFast) bsE) full]

/-- Kernel proof of `sbConcat a (sbConcatList bsE) = full`. -/
public def mkSbConcatAndListEq (a bsE full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat_sbConcatList_eq_of_fast)
    #[a, bsE, full, mkBltLen a, mkAllBltLen bsE,
      mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``sbConcatFast) a (mkApp (mkConst ``sbConcatListFast) bsE)) full]

/-- Kernel proof of `prop` via `of_decide_eq_true` with `mkDefEqRefl`. -/
public def mkDecideTrue (prop : Lean.Expr) : MetaM Lean.Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) prop)
  let lhs := mkApp2 (mkConst ``decide) prop inst
  let h := mkDefEqRefl (mkConst ``Bool) lhs (mkConst ``Bool.true)
  pure <| mkApp3 (mkConst ``of_decide_eq_true) prop inst h

/-- Kernel proof of `sbE.len < 2 ^ 32`. -/
public def mkLenLt32 (sbE : Lean.Expr) : MetaM Lean.Expr := do
  mkDecideProof (← mkLt (mkApp (mkConst ``SizedBytes.len) sbE) (mkNatLit (2 ^ 32)))

/-- Declare `ns.invBitMask : Nat` and `ns.invBit : Fin stateSzE → Bool`, returning both constants.
-/
public def declareInvBitDefs (ns : Name) (stateSzE : Lean.Expr) (invMaskVal : Nat) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let finStTy := mkApp (mkConst ``Fin) stateSzE
  let invMaskNm := ns ++ `invBitMask
  addDeclHB <| .defnDecl
    { name := invMaskNm, levelParams := [], type := mkConst ``Nat, value := mkNatLit invMaskVal
    , hints := .abbrev, safety := .safe }
  let invMaskC := mkConst invMaskNm
  let invBitNm := ns ++ `invBit
  let invBitVal ← withLocalDeclD `u finStTy fun uF => do
    mkLambdaFVars #[uF] (mkApp2 (mkConst ``Nat.testBit) invMaskC (← mkAppM ``Fin.val #[uF]))
  addDeclHB <| .defnDecl
    { name := invBitNm, levelParams := [], type := ← mkArrow finStTy (mkConst ``Bool)
    , value := invBitVal, hints := .abbrev, safety := .safe }
  return (invMaskC, mkConst invBitNm)

/-- Transport a `sha256Digest nlSbExpr.toList = expected` proof across definitional equality
`nlSbExpr = nlC` and factor it out as a checked theorem `ns._chk_<tag>`. -/
public def transportSha256Eq (ns : Name) (tag : String) (nlSbExpr nlC hShaExpr : Lean.Expr) :
    MetaM Lean.Expr := do
  let hNlEq := mkDefEqRefl (mkConst ``SizedBytes) nlSbExpr nlC
  let hShaTy ← inferType hShaExpr
  let shaFn := (hShaTy.getArg! 1).appFn!
  let shaRhs := hShaTy.getArg! 2
  let shaLam := mkLambda `s .default (mkConst ``SizedBytes)
    (mkApp3 (mkConst ``Eq [.succ .zero])
      (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      (mkApp shaFn (mkApp (mkConst ``SizedBytes.toList) (mkBVar 0)))
      shaRhs)
  addCheckedThm ns tag (← mkEqMP (← mkCongrArg shaLam hNlEq) hShaExpr)

/-- Execute verified x86-64 `sha256HashProc` on `nlBytes`, check against `expectedBytes`, and
declare `ns.bioNetlist_bytes` and `ns.bioNetlist_sha256_verified`. -/
public def declareAttestedBioSha256 (callerTag : String) (ns : Name) (nlBytes : ByteArray)
    (expectedConst : Name) (expectedBytes : List UInt8)
    (shaThmName : Name := ``sha256Digest_eq_of_runExecPost) : MetaM Unit := do
  let (res, hPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``sha256HashProc) #[nlBytes] {}
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "{callerTag}: sha256HashProc failed (rc={res.rc}, nOut={res.outputs.size})"
  let gotBA := res.outputs[0]!
  unless gotBA.toList == expectedBytes do
    throwError "{callerTag}: SHA-256 mismatch against pinned digest"
  Core.withCurrHeartbeats do
    let parts ← Tier1.PostKit.destructNativePost hPost 1 (some 1)
    let msgSb := parts.inSbs[0]!
    let outSb := (parts.outSbs?.getD #[])[0]!
    let expectedE := mkConst expectedConst
    let hOut := Tier1.PostKit.mkSbToListEqOfList outSb expectedE
    let prf := mkApp6 (mkConst shaThmName) msgSb outSb parts.rcE expectedE hPost hOut
    let bytesNm := ns ++ `bioNetlist_bytes
    addDeclHB <| .defnDecl
      { name := bytesNm, levelParams := [], type := mkConst ``SizedBytes, value := msgSb
      , hints := .regular 0, safety := .safe }
    let thmTy ← mkEq
      (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkConst bytesNm)))
      expectedE
    addDeclHB <| .thmDecl
      { name := ns ++ `bioNetlist_sha256_verified, levelParams := []
      , type := thmTy, value := prf }

/-- Build and check the factored `ModWordPkg` `SizedBytes` equality proof `ns._chk_pkgEq`. -/
public def buildModWordPkgEqProof (callerTag : String) (ns : Name) (pkgConst : Name)
    (fns : Array ModWordFn) (hdrFnName pkgEqLemma : Name) (pkgC : Lean.Expr) :
    MetaM Lean.Expr := do
  let sbTy := mkConst ``SizedBytes
  let pkgVal := (← getConstInfo pkgConst).value!
  let mut cur := (pkgVal.getArg! 0).getArg! 1
  let mut fnExprs : Array Lean.Expr := #[]
  while true do
    match cur with
    | .letE _ _ v b _ => cur := b.instantiate1 v
    | _ =>
      if cur.isAppOfArity ``List.cons 3 then
        fnExprs := fnExprs.push (cur.getArg! 1)
        cur := cur.getArg! 2
      else break
  if fnExprs.size != fns.size then
    throwError "{callerTag}: expected {fns.size} fn exprs in {pkgConst}, got {fnExprs.size}"
  let mut litExprs : Array Lean.Expr := Array.mkEmpty fns.size
  let mut eqPrfs : Array Lean.Expr := Array.mkEmpty fns.size
  let encFnC := mkConst ``encodeModWordFnSizedFast
  for i in [0:fns.size] do
    let litE := mkSbLit (encodeModWordFnBA fns[i]!)
    litExprs := litExprs.push litE
    let lhs := mkApp encFnC fnExprs[i]!
    let ty ← mkEq lhs litE
    let nm := ns ++ Name.mkSimple s!"_chk_pkgFn_{i}"
    addDeclHB <| .thmDecl
      { name := nm, levelParams := [], type := ty, value := mkDefEqRefl sbTy lhs litE }
    eqPrfs := eqPrfs.push (mkConst nm)
  let nilSb := mkApp (mkConst ``List.nil [.zero]) sbTy
  let mut hMap :=
    mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``List [.zero]) sbTy) nilSb
  let mut lhsAcc := nilSb
  let mut rhsAcc := nilSb
  for revI in [0:fns.size] do
    let i := fns.size - 1 - revI
    let lhsI := mkApp encFnC fnExprs[i]!
    let rhsI := litExprs[i]!
    hMap := mkAppN (mkConst ``list_cons_eq) #[sbTy, lhsI, rhsI, lhsAcc, rhsAcc, eqPrfs[i]!, hMap]
    lhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy lhsI lhsAcc
    rhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy rhsI rhsAcc
  let hConcat := mkDefEqRefl sbTy
    (mkApp2 (mkConst ``sbConcatFast)
      (mkApp (mkConst hdrFnName) (mkNatLit fns.size))
      (mkApp (mkConst ``sbConcatListFast) rhsAcc))
    pkgC
  addCheckedThm ns "pkgEq" <|
    mkAppN (mkConst pkgEqLemma) #[pkgC, rhsAcc, mkBltLen pkgC, hMap, hConcat]

/-- Bundled shard, trim-witness, cover, and non-mul CEC kernel proofs. -/
public structure ZeroGapShardProofs where
  origHdr20Sb : Lean.Expr
  origBodySb  : Lean.Expr
  nonMulListE : Lean.Expr
  mulTriple   : Lean.Expr
  mulSubSb    : Lean.Expr
  hOrigHdrV   : Lean.Expr
  hOrigBodyV  : Lean.Expr
  hOrigSplit  : Lean.Expr
  hOrigHdrLen : Lean.Expr
  hOrigOutEq  : Lean.Expr
  hOutValid   : Lean.Expr
  hAlign      : Lean.Expr
  hOrigIdxLen : Lean.Expr
  hTrimAll    : Lean.Expr
  hEntEq      : Lean.Expr
  hCovSplit   : Lean.Expr
  hNonMulAll  : Lean.Expr

/-- Lemma names supplied by callers for `buildZeroGapShardProofs` (keeps `ZeroGapMeta` free of
`Layer4Core` / Kissat proof imports). -/
public structure ZeroGapShardLemmas where
  sbMod4Lemma     : Name
  origIdxLenLemma : Name
  trimSplitLemma  : Name
  miterEquivLemma : Name

/-- Construct and factor out all per-shard trim-witness, output-cover, and non-mul CEC proofs. -/
public def buildZeroGapShardProofs (ns : Name) (cecWorkCap : Nat) (lemmas : ZeroGapShardLemmas)
    (origCec2BA : ByteArray) (origOutCount totalEnt : Nat)
    (nonMulShards : Array LiveShardSplitData) (mulShard : LiveShardSplitData)
    (nonMulCecPrfs : Array Lean.Expr) (origSb coverSb : Lean.Expr) :
    MetaM ZeroGapShardProofs := do
  let sbTy := mkConst ``SizedBytes
  let natTy := mkConst ``Nat
  let pairSbTy ← mkAppM ``Prod #[sbTy, sbTy]
  let tripleSbTy ← mkAppM ``Prod #[sbTy, pairSbTy]
  let allShardData := nonMulShards.push mulShard
  let nAll := allShardData.size
  let mut tripleExprs : Array Lean.Expr := Array.mkEmpty nAll
  let mut outValPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut alignPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut origIdxPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut trimPrfs : Array Lean.Expr := Array.mkEmpty nAll
  let mut nonMulEquivPrfs : Array Lean.Expr := Array.mkEmpty nonMulShards.size
  for i in [0:nAll] do
    let sd := allShardData[i]!
    let (tSbs, oT) ← Core.withCurrHeartbeats <| destructNativePost sd.hTrimPost 3
    let subSb := tSbs[1]!; let witSb := tSbs[2]!
    let origIdxSb := mkSbLit sd.origIdxBA; let outIdxsSb := mkSbLit sd.outIdxsBA
    let hdr20Sb := mkSbLit (sd.subCec2BA.extract 0 20)
    let bodySb := mkSbLit (sd.subCec2BA.extract 20 sd.subCec2BA.size)
    let pairE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy sbTy origIdxSb outIdxsSb
    let tripleE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy pairSbTy subSb pairE
    tripleExprs := tripleExprs.push tripleE
    let hV1 := mkSbValidProof origIdxSb; let hV2 := mkSbValidProof outIdxsSb
    outValPrfs := outValPrfs.push hV2
    let hMod := mkDefEqRefl natTy
      (← mkAppM ``HMod.hMod #[mkApp (mkConst ``SizedBytes.len) outIdxsSb, mkNatLit 4]) (mkNatLit 0)
    alignPrfs := alignPrfs.push (mkApp2 (mkConst lemmas.sbMod4Lemma) outIdxsSb hMod)
    let hHdrV := mkSbValidProof hdr20Sb; let hBodyV := mkSbValidProof bodySb
    let hSubSplit := mkSbConcatEq hdr20Sb bodySb subSb
    let hHdrLen ← mkDecideProof (← mkLe (mkNatLit 16) (mkApp (mkConst ``SizedBytes.len) hdr20Sb))
    let rd12 := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) hdr20Sb) (mkNatLit 12))
    let hMatch := mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) origIdxSb)
      (← mkMul (mkNatLit 4) rd12)
    origIdxPrfs := origIdxPrfs.push <|
      mkAppN (mkConst lemmas.origIdxLenLemma)
        #[origIdxSb, subSb, hdr20Sb, bodySb, hHdrV, hBodyV, hSubSplit, hHdrLen, hMatch]
    let hWitSplit := mkSbConcatEq origIdxSb outIdxsSb witSb
    trimPrfs := trimPrfs.push <|
      mkAppN (mkConst lemmas.trimSplitLemma)
        #[origSb, subSb, witSb, origIdxSb, outIdxsSb, oT, hV1, hV2, hWitSplit, sd.hTrimPost]
    if i < nonMulShards.size then
      let hCec := nonMulCecPrfs[i]!
      let (cSbs, oC) ← destructNativePost hCec 2
      nonMulEquivPrfs := nonMulEquivPrfs.push <|
        mkAppN (mkConst lemmas.miterEquivLemma) #[mkNatLit cecWorkCap, subSb, cSbs[1]!, oC, hCec]
  let nonMulTriples := tripleExprs.extract 0 nonMulShards.size
  let mulTriple := tripleExprs[nonMulShards.size]!
  let mulSubSb := mulTriple.getArg! 2
  let nonMulListE := nonMulTriples.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)
  let mkAllForall (prfs : Array Lean.Expr) (mkProp : Lean.Expr → MetaM Lean.Expr) :
      MetaM Lean.Expr := do
    let (_, p) ← buildListForallGen tripleSbTy tripleExprs prfs mkProp; return p
  let hOutValid ← mkAllForall outValPrfs fun tF => do
    pure (mkApp (mkConst ``SizedBytes.Valid) (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]))
  let hAlign ← mkAllForall alignPrfs fun tF => do
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    let l ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s2]
    mkEq (← mkAppM ``HMod.hMod #[l, mkNatLit 4]) (mkNatLit 0)
  let hOrigIdxLen ← mkAllForall origIdxPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]; let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      let lenL ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s1]
      let gSz ← mkAppM ``Array.size
        #[mkApp (mkConst ``Aig.nodes) (mkApp (mkConst ``CecProb.orig) pF)]
      mkForallFVars #[pF] (mkForall `hSub .default parseTy (← mkEq lenL (← mkMul (mkNatLit 4) gSz)))
  let hTrimAll ← mkAllForall trimPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    let witL ← mkAppM ``HAppend.hAppend
      #[mkApp (mkConst ``SizedBytes.toList) s1, mkApp (mkConst ``SizedBytes.toList) s2]
    let insArr ← mkArrayLit (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      [mkApp (mkConst ``SizedBytes.toList) origSb, mkApp (mkConst ``SizedBytes.toList) s0, witL]
    let pred ← withLocalDeclD `obs (mkConst ``NativeObs) fun obsF => do
      let p1 := mkApp2 (mkConst ``trimWitnessPost) insArr obsF
      let p2 ← mkEq (mkApp (mkConst ``NativeObs.rc) obsF)
        (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1))
      mkLambdaFVars #[obsF] (mkApp2 (mkConst ``And) p1 p2)
    mkAppM ``Exists #[pred]
  let (_, hNonMulAll) ← buildListForallGen tripleSbTy nonMulTriples nonMulEquivPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      mkForallFVars #[pF] (mkForall `hSub .default parseTy
        (mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) pF)))
  let allListE ← mkAppM ``HAppend.hAppend
    #[nonMulListE, mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy mulTriple
      (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)]
  let projOutLam ← withLocalDeclD `t tripleSbTy fun tF => do
    mkLambdaFVars #[tF] (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]])
  let flatListE ← mkAppM ``List.map #[projOutLam, allListE]
  let flatSbE := mkApp (mkConst ``sbConcatList) flatListE
  let origHdr20Sb := mkSbLit (origCec2BA.extract 0 20)
  let origBodySb := mkSbLit (origCec2BA.extract 20 origCec2BA.size)
  let hOrigHdrV := mkSbValidProof origHdr20Sb; let hOrigBodyV := mkSbValidProof origBodySb
  let hOrigSplit := mkSbConcatEq origHdr20Sb origBodySb origSb
  let hOrigHdrLen ← mkDecideProof
    (← mkLe (mkNatLit 20) (mkApp (mkConst ``SizedBytes.len) origHdr20Sb))
  let rd16 := mkApp (mkConst ``UInt32.toNat)
    (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) origHdr20Sb) (mkNatLit 16))
  let hOrigOutEq := mkDefEqRefl natTy rd16 (mkNatLit origOutCount)
  let hEntEq := mkDefEqRefl natTy
    (← mkAppM ``HDiv.hDiv #[mkApp (mkConst ``SizedBytes.len) flatSbE, mkNatLit 4])
    (mkNatLit totalEnt)
  let covHdrSbE := mkApp (mkConst ``SizedBytes.ofList)
    (mkApp2 (mkConst ``encodeCoverHdr) (mkNatLit origOutCount) (mkNatLit totalEnt))
  let hCovSplit := mkSbConcatAndListEq covHdrSbE flatListE coverSb
  let hOrigSplit ← addCheckedThm ns "origSplit" hOrigSplit
  let hOrigOutEq ← addCheckedThm ns "origOutEq" hOrigOutEq
  let hOutValid ← addCheckedThm ns "outValid" hOutValid
  let hAlign ← addCheckedThm ns "align" hAlign
  let hOrigIdxLen ← addCheckedThm ns "origIdxLen" hOrigIdxLen
  let hTrimAll ← addCheckedThm ns "trimAll" hTrimAll
  let hEntEq ← addCheckedThm ns "entEq" hEntEq
  let hCovSplit ← addCheckedThm ns "covSplit" hCovSplit
  let hNonMulAll ← addCheckedThm ns "nonMulAll" hNonMulAll
  return { origHdr20Sb, origBodySb, nonMulListE, mulTriple, mulSubSb, hOrigHdrV, hOrigBodyV
         , hOrigSplit, hOrigHdrLen, hOrigOutEq, hOutValid, hAlign, hOrigIdxLen, hTrimAll
         , hEntEq, hCovSplit, hNonMulAll }

/-- Bundled MulCut framing & length-bound kernel proofs (`MCL1`). -/
public structure MulCutFramingProofs where
  hBufLens    : Lean.Expr
  hCutsValid  : Lean.Expr
  hCutsFrame  : Lean.Expr
  hLanesFrame : Lean.Expr

/-- Construct and factor out the 4 `MCL1` MulCut framing/validity/length-bound kernel proofs. -/
public def buildMulCutFramingProofs (ns : Name) (cutsTagPrefix : String)
    (mulSubSb shellSb goldCutSb implCutSb cutsAndSubSb bvpLanesSb arListE : Lean.Expr)
    (bvpSbs : Array Lean.Expr) : MetaM MulCutFramingProofs := do
  let sbTy := mkConst ``SizedBytes
  let p32 := mkNatLit (2 ^ 32)
  let arVLPrfs ← bvpSbs.mapM fun sbE => do
    mkAppM ``And.intro #[mkSbValidProof sbE, ← mkLenLt32 sbE]
  let (_, hArVLAll) ← buildListForallGen sbTy bvpSbs arVLPrfs fun sbF => do
    mkAppM ``And #[mkApp (mkConst ``SizedBytes.Valid) sbF,
      ← mkLt (mkApp (mkConst ``SizedBytes.len) sbF) p32]
  let hBufLens ← addCheckedThm ns "mulBufLens" <| ← mkAppM ``And.intro #[← mkLenLt32 mulSubSb,
    ← mkAppM ``And.intro #[← mkLenLt32 shellSb,
      ← mkAppM ``And.intro #[← mkLenLt32 goldCutSb,
        ← mkAppM ``And.intro #[← mkLenLt32 implCutSb, hArVLAll]]]]
  let hCutsValid ← addCheckedThm ns s!"{cutsTagPrefix}cutsValid" <| ← mkAppM ``And.intro
    #[mkSbValidProof mulSubSb,
      ← mkAppM ``And.intro #[mkSbValidProof shellSb,
        ← mkAppM ``And.intro #[mkSbValidProof goldCutSb, mkSbValidProof implCutSb]]]
  let cutsListE := [mulSubSb, shellSb, goldCutSb, implCutSb].foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) sbTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) sbTy)
  let hCutsFrame ← addCheckedThm ns s!"{cutsTagPrefix}cutsFrame" <|
    mkSbConcatListEq (mkApp (mkConst ``frameSbList) cutsListE) cutsAndSubSb
  let hLanesFrame ← addCheckedThm ns s!"{cutsTagPrefix}lanesFrame" <|
    mkSbConcatListEq (mkApp (mkConst ``frameSbList) arListE) bvpLanesSb
  return { hBufLens, hCutsValid, hCutsFrame, hLanesFrame }

/-- Chip-parameterized configuration for `buildZeroGapBoundaryProofs`. -/
public structure ZeroGapBoundaryCfg where
  inSz             : Nat
  stateSz          : Nat
  nPo              : Nat
  inSzE            : Lean.Expr
  stateSzE         : Lean.Expr
  outSzE           : Lean.Expr
  piLitFnName      : Name
  poSrcFnName      : Name
  mwwHdrLemma      : Name
  mwwStOffLemma    : Name
  mwwRootInPiLemma : Name
  mwwRootInStLemma : Name
  mwwPoIdxLemma    : Name
  mwwRmapLemma     : Name
  emapPiBndLemma   : Name
  emapFlopLemma    : Name
  rmapFwdE         : Lean.Expr
  rmapInvE         : Lean.Expr
  rmapChkE         : Lean.Expr
  mwwBA            : ByteArray
  emapBA           : ByteArray

/-- Bundled `MWW1` and `EMAP` symbolic `SizedBytes` boundary slice kernel proofs. -/
public structure ZeroGapBoundaryProofs where
  hWordHdr   : Lean.Expr
  hEmapDims  : Lean.Expr
  hOrigAVal  : Lean.Expr
  hMwwInPi   : Lean.Expr
  hMwwInSt   : Lean.Expr
  hEmapPiBnd : Lean.Expr
  hEmapFlop  : Lean.Expr
  hRmapAgree : Lean.Expr
  hPoIdxEq   : Lean.Expr

/-- Construct and factor out all 9 `MWW1`/`EMAP` symbolic `SizedBytes` boundary slice proofs. -/
public def buildZeroGapBoundaryProofs (ns : Name) (cfg : ZeroGapBoundaryCfg)
    (invMaskC origSb wordWitSb emapSb : Lean.Expr) (sp : ZeroGapShardProofs) :
    MetaM ZeroGapBoundaryProofs := do
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let stateSzE := cfg.stateSzE; let inSzE := cfg.inSzE; let outSzE := cfg.outSzE
  let nFns := rdU32BAMeta cfg.mwwBA 4
  let nFr := rdU32BAMeta cfg.mwwBA 8
  let nSl := rdU32BAMeta cfg.mwwBA 12
  let nSL := rdU32BAMeta cfg.mwwBA 16
  let nAux := rdU32BAMeta cfg.mwwBA 20
  let rootFrOff := mwwFrameMetaOff nFns + 8 * (nFr - 1)
  let rootBase := rdU32BAMeta cfg.mwwBA (rootFrOff + 4)
  let rootSlOff := mwwSlotMetaOff nFns nFr + 12 * rootBase
  let rootInLitOff := rdU32BAMeta cfg.mwwBA rootSlOff
  let piByteOff := mwwSlotLitsOff nFns nFr nSl + 4 * rootInLitOff
  let stByteOff := piByteOff + 4 * cfg.inSz
  let stEndOff := stByteOff + 4 * cfg.stateSz
  let poByteOff := mwwPoIdxOff nFns nFr nSl nSL nAux
  let rmByteOff := mwwRmapOff nFns nFr nSl nSL nAux cfg.nPo
  let sliceSb (ba : ByteArray) (lo hi : Nat) : Lean.Expr := mkSbLit (ba.extract lo hi)
  let wHdr40Sb := sliceSb cfg.mwwBA 0 40
  let wRest0Sb := sliceSb cfg.mwwBA 40 cfg.mwwBA.size
  let hWHdrSp := mkSbConcatEq wHdr40Sb wRest0Sb wordWitSb
  let mkHdrRd (off : Nat) : Lean.Expr := mkApp (mkConst ``UInt32.toNat)
    (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) wHdr40Sb) (mkNatLit off))
  let hWordHdr := mkAppN (mkConst cfg.mwwHdrLemma)
    #[ wHdr40Sb, wRest0Sb, wordWitSb, mkSbValidProof wHdr40Sb, mkSbValidProof wRest0Sb, hWHdrSp
     , ← mkDecideProof (← mkLe (mkNatLit 40) (mkApp (mkConst ``SizedBytes.len) wHdr40Sb))
     , mkDefEqRefl natTy (mkHdrRd 24) (mkNatLit cfg.nPo)
     , mkDefEqRefl natTy (mkHdrRd 28) stateSzE
     , mkDefEqRefl natTy (mkHdrRd 32) stateSzE
     , mkDefEqRefl natTy (mkHdrRd 36) outSzE ]
  let wPrePiSb := sliceSb cfg.mwwBA 0 piByteOff
  let wPiSb := sliceSb cfg.mwwBA piByteOff stByteOff
  let wPostPiSb := sliceSb cfg.mwwBA stByteOff cfg.mwwBA.size
  let wPreStSb := sliceSb cfg.mwwBA 0 stByteOff
  let wStSb := sliceSb cfg.mwwBA stByteOff stEndOff
  let wPostStSb := sliceSb cfg.mwwBA stEndOff cfg.mwwBA.size
  let wPrePoSb := sliceSb cfg.mwwBA 0 poByteOff
  let wPoSb := sliceSb cfg.mwwBA poByteOff rmByteOff
  let wRmSb := sliceSb cfg.mwwBA rmByteOff cfg.mwwBA.size
  let wPreRmSb := sliceSb cfg.mwwBA 0 rmByteOff
  let eNPi := rdU32BAMeta cfg.emapBA 8
  let eHdr24Sb := sliceSb cfg.emapBA 0 24
  let eRest0Sb := sliceSb cfg.emapBA 24 cfg.emapBA.size
  let ePiSb := sliceSb cfg.emapBA 24 (24 + 4 * eNPi)
  let ePostPiSb := sliceSb cfg.emapBA (24 + 4 * eNPi) cfg.emapBA.size
  let ePreFlSb := sliceSb cfg.emapBA 0 (24 + 4 * eNPi)
  let eFlSb := sliceSb cfg.emapBA (24 + 4 * eNPi) (24 + 4 * (eNPi + cfg.stateSz))
  let ePostFlSb := sliceSb cfg.emapBA (24 + 4 * (eNPi + cfg.stateSz)) cfg.emapBA.size
  let hOrigAVal ← do
    let rd8 := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) sp.origHdr20Sb) (mkNatLit 8))
    let hGe ← mkDecideProof (← mkLe (← mkAdd inSzE stateSzE) rd8)
    let hEq8 := mkAppN (mkConst ``rdU32At_sbConcat_left)
      #[sp.origHdr20Sb, sp.origBodySb, origSb, mkNatLit 8, sp.hOrigHdrV, sp.hOrigBodyV,
        sp.hOrigSplit,
        ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) sp.origHdr20Sb))]
    let hEq8N ← mkCongrArg (mkConst ``UInt32.toNat) hEq8
    let leLam ← withLocalDeclD `x natTy fun xF => do
      mkLambdaFVars #[xF] (← mkLe (← mkAdd inSzE stateSzE) xF)
    mkEqMPR (← mkCongrArg leLam hEq8N) hGe
  let hEmapSp0 := mkSbConcatEq eHdr24Sb eRest0Sb emapSb
  let mkEmapRdWordEq (idx want : Nat) : MetaM Lean.Expr := do
    let hRdU := mkAppN (mkConst ``rdU32At_sbConcat_left)
      #[eHdr24Sb, eRest0Sb, emapSb, mkNatLit (4 * idx), mkSbValidProof eHdr24Sb,
        mkSbValidProof eRest0Sb, hEmapSp0,
        ← mkDecideProof (← mkLe (mkNatLit (4 * idx + 4))
          (mkApp (mkConst ``SizedBytes.len) eHdr24Sb))]
    let hLenE ← mkDecideProof (← mkLe (mkNatLit (4 * idx + 4))
      (mkApp (mkConst ``SizedBytes.len) emapSb))
    let leLam ← withLocalDeclD `l natTy fun lF => do
      mkLambdaFVars #[lF] (← mkLe (mkNatLit (4 * idx + 4)) lF)
    let hLenList ← mkEqMPR
      (← mkCongrArg leLam (mkApp (mkConst ``SizedBytes.toList_length) emapSb)) hLenE
    let h32 := mkAppN (mkConst ``rd32At_eq_rdU32At)
      #[mkApp (mkConst ``SizedBytes.toList) emapSb, mkNatLit (4 * idx), hLenList]
    let hComb ← mkEqTrans h32 hRdU
    mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hComb)
      (mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
        (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) eHdr24Sb)
          (mkNatLit (4 * idx)))) (mkNatLit want))
  let hEmapNPi ← mkEmapRdWordEq 2 eNPi
  let hEmapNFlop ← mkEmapRdWordEq 3 cfg.stateSz
  let hEmapNPo ← mkEmapRdWordEq 4 cfg.nPo
  let hEmapDims ← mkAppM ``And.intro #[hEmapNFlop, hEmapNPo]
  let mkMwwWordEq (off val : Nat) : MetaM Lean.Expr := do
    if off + 4 ≤ 40 then
      let hRd := mkAppN (mkConst ``rdU32At_sbConcat_left)
        #[wHdr40Sb, wRest0Sb, wordWitSb, mkNatLit off, mkSbValidProof wHdr40Sb,
          mkSbValidProof wRest0Sb, hWHdrSp,
          ← mkDecideProof (← mkLe (mkNatLit (off + 4))
            (mkApp (mkConst ``SizedBytes.len) wHdr40Sb))]
      mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hRd)
        (mkDefEqRefl natTy (mkHdrRd off) (mkNatLit val))
    else
      let preS := sliceSb cfg.mwwBA 0 off
      let midS := sliceSb cfg.mwwBA off (off + 4)
      let postS := sliceSb cfg.mwwBA (off + 4) cfg.mwwBA.size
      let hSp := mkSbConcat3Eq preS midS postS wordWitSb
      let hOff := mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) preS) (mkNatLit off)
      let hMid := mkAppN (mkConst ``rdU32At_sbMiddle0)
        #[preS, midS, postS, wordWitSb, mkNatLit off, mkSbValidProof preS, mkSbValidProof midS,
          mkSbValidProof postS, hSp, hOff,
          ← mkDecideProof (← mkLe (mkNatLit 4) (mkApp (mkConst ``SizedBytes.len) midS))]
      mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hMid)
        (mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
          (mkApp2 (mkConst ``sbWord32) midS (mkNatLit 0))) (mkNatLit val))
  let hW4 ← mkMwwWordEq 4 nFns
  let hW8 ← mkMwwWordEq 8 nFr
  let hW12 ← mkMwwWordEq 12 nSl
  let hW16 ← mkMwwWordEq 16 nSL
  let hW20 ← mkMwwWordEq 20 nAux
  let hW24 ← mkMwwWordEq 24 cfg.nPo
  let hRootBase ← mkMwwWordEq (rootFrOff + 4) rootBase
  let hRootInOff ← mkMwwWordEq rootSlOff rootInLitOff
  let hFrOff := mkDefEqRefl natTy
    (← mkAdd (← mkAdd (mkApp (mkConst ``mwwFrameMetaOff) (mkNatLit nFns))
      (← mkMul (mkNatLit 8) (← mkSub (mkNatLit nFr) (mkNatLit 1)))) (mkNatLit 4))
    (mkNatLit (rootFrOff + 4))
  let hSlOff := mkDefEqRefl natTy
    (← mkAdd (mkApp2 (mkConst ``mwwSlotMetaOff) (mkNatLit nFns) (mkNatLit nFr))
      (← mkMul (mkNatLit 12) (mkNatLit rootBase)))
    (mkNatLit rootSlOff)
  let hPiOffConst := mkDefEqRefl natTy
    (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
      (← mkMul (mkNatLit 4) (mkNatLit rootInLitOff)))
    (mkApp (mkConst ``SizedBytes.len) wPrePiSb)
  let hStOffConst := mkDefEqRefl natTy
    (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
      (← mkMul (mkNatLit 4) (← mkAdd (mkNatLit rootInLitOff) inSzE)))
    (mkApp (mkConst ``SizedBytes.len) wPreStSb)
  let hPoOffConst := mkDefEqRefl natTy
    (mkAppN (mkConst ``mwwPoIdxOff)
      #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux])
    (mkApp (mkConst ``SizedBytes.len) wPrePoSb)
  let hRmOffConst := mkDefEqRefl natTy
    (mkAppN (mkConst ``mwwRmapOff)
      #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux, mkNatLit cfg.nPo])
    (mkApp (mkConst ``SizedBytes.len) wPreRmSb)
  let hPiOffEq := mkAppN (mkConst ``mwwPiOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
      mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
      mkApp (mkConst ``SizedBytes.len) wPrePiSb,
      hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hPiOffConst]
  let hStOffEq := mkAppN (mkConst cfg.mwwStOffLemma)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
      mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
      mkApp (mkConst ``SizedBytes.len) wPreStSb,
      hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hStOffConst]
  let hPoOffEq := mkAppN (mkConst ``mwwPoOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
      mkApp (mkConst ``SizedBytes.len) wPrePoSb,
      hW4, hW8, hW12, hW16, hW20, hPoOffConst]
  let hRmOffEq := mkAppN (mkConst ``mwwRmOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
      mkNatLit cfg.nPo, mkApp (mkConst ``SizedBytes.len) wPreRmSb,
      hW4, hW8, hW12, hW16, hW20, hW24, hRmOffConst]
  let hMwwInPi ← do
    let pred ← withLocalDeclD `k natTy fun kF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      mkLambdaFVars #[kF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst cfg.piLitFnName) kF])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wPiSb, pred, mkNatLit 0, inSzE]
    pure <| mkAppN (mkConst cfg.mwwRootInPiLemma)
      #[ wordWitSb, wPrePiSb, wPiSb, wPostPiSb
       , mkSbValidProof wPrePiSb, mkSbValidProof wPiSb, mkSbValidProof wPostPiSb
       , mkSbConcat3Eq wPrePiSb wPiSb wPostPiSb wordWitSb, hPiOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) inSzE) (mkApp (mkConst ``SizedBytes.len) wPiSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hMwwInSt ← do
    let pred ← withLocalDeclD `g natTy fun gF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let idx ← mkMul (mkNatLit 2) (← mkAdd (← mkAdd inSzE (mkNatLit 1)) gF)
      mkLambdaFVars #[gF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) idx])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wStSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst cfg.mwwRootInStLemma)
      #[ wordWitSb, wPreStSb, wStSb, wPostStSb
       , mkSbValidProof wPreStSb, mkSbValidProof wStSb, mkSbValidProof wPostStSb
       , mkSbConcat3Eq wPreStSb wStSb wPostStSb wordWitSb, hStOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) wStSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hPoIdxEq ← do
    let pred ← withLocalDeclD `j natTy fun jF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      mkLambdaFVars #[jF, wF] (← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) wF,
        mkApp (mkConst cfg.poSrcFnName) jF])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wPoSb, pred, mkNatLit 0, mkNatLit cfg.nPo]
    pure <| mkAppN (mkConst cfg.mwwPoIdxLemma)
      #[ wordWitSb, wPrePoSb, wPoSb, wRmSb
       , mkSbValidProof wPrePoSb, mkSbValidProof wPoSb, mkSbValidProof wRmSb
       , mkSbConcat3Eq wPrePoSb wPoSb wRmSb wordWitSb, hPoOffEq
       , ← mkDecideProof (← mkLe (mkNatLit (4 * cfg.nPo)) (mkApp (mkConst ``SizedBytes.len) wPoSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hRmapAgree ← do
    let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c1 ← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) sh,
        mkApp2 (mkConst ``PackedPerm16k.get) cfg.rmapFwdE uF]
      let lo ← mkAppM ``HAnd.hAnd #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c2 ← mkAppM ``BEq.beq #[← mkAppM ``bne #[lo, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)],
        mkApp2 (mkConst ``Nat.testBit) invMaskC uF]
      mkLambdaFVars #[uF, wF] (mkApp2 (mkConst ``and) c1 c2)
    let chkE := mkAppN (mkConst ``checkSbWords) #[wRmSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst cfg.mwwRmapLemma)
      #[ wordWitSb, wPreRmSb, wRmSb, cfg.rmapFwdE, cfg.rmapInvE, cfg.rmapChkE, invMaskC
       , mkSbValidProof wPreRmSb, mkSbValidProof wRmSb
       , mkSbConcatEq wPreRmSb wRmSb wordWitSb, hRmOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) wRmSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hEmapPiBnd ← do
    let pred ← withLocalDeclD `i natTy fun iF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let c1 ← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0xFFFFFFFF)]
      let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c2 ← mkDecide (← mkLe (mkApp (mkConst ``UInt32.toNat) sh) inSzE)
      mkLambdaFVars #[iF, wF] (mkApp2 (mkConst ``or) c1 c2)
    let chkE := mkAppN (mkConst ``checkSbWords) #[ePiSb, pred, mkNatLit 0, mkNatLit eNPi]
    pure <| mkAppN (mkConst cfg.emapPiBndLemma)
      #[ emapSb, eHdr24Sb, ePiSb, ePostPiSb, mkNatLit eNPi
       , mkSbValidProof eHdr24Sb, mkSbValidProof ePiSb, mkSbValidProof ePostPiSb
       , mkSbConcat3Eq eHdr24Sb ePiSb ePostPiSb emapSb
       , mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) eHdr24Sb) (mkNatLit 24), hEmapNPi
       , ← mkDecideProof (← mkLe (mkNatLit (4 * eNPi)) (mkApp (mkConst ``SizedBytes.len) ePiSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hEmapFlop ← do
    let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let base := mkApp (mkConst ``UInt32.ofNat) (← mkMul (mkNatLit 2)
        (← mkAdd (← mkAdd inSzE (mkNatLit 1))
          (mkApp2 (mkConst ``PackedPerm16k.get) cfg.rmapFwdE uF)))
      let invU ← mkAppM ``ite #[← mkEq (mkApp2 (mkConst ``Nat.testBit) invMaskC uF)
        (mkConst ``Bool.true),
        mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1), mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)]
      let rhs ← mkAppM ``HXor.hXor #[base, invU]
      mkLambdaFVars #[uF, wF] (← mkAppM ``BEq.beq #[wF, rhs])
    let chkE := mkAppN (mkConst ``checkSbWords) #[eFlSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst cfg.emapFlopLemma)
      #[ emapSb, ePreFlSb, eFlSb, ePostFlSb, mkNatLit eNPi
       , cfg.rmapFwdE, cfg.rmapInvE, cfg.rmapChkE, invMaskC
       , mkSbValidProof ePreFlSb, mkSbValidProof eFlSb, mkSbValidProof ePostFlSb
       , mkSbConcat3Eq ePreFlSb eFlSb ePostFlSb emapSb, hEmapNPi
       , mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) ePreFlSb)
           (← mkMul (mkNatLit 4) (mkApp (mkConst ``offEmapFlop) (mkNatLit eNPi)))
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) eFlSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hWordHdr ← addCheckedThm ns "wordHdr" hWordHdr
  let hEmapDims ← addCheckedThm ns "emapDims" hEmapDims
  let hOrigAVal ← addCheckedThm ns "origAVal" hOrigAVal
  let hMwwInPi ← addCheckedThm ns "mwwInPi" hMwwInPi
  let hMwwInSt ← addCheckedThm ns "mwwInSt" hMwwInSt
  let hPoIdxEq ← addCheckedThm ns "poIdxEq" hPoIdxEq
  let hRmapAgree ← addCheckedThm ns "rmapAgree" hRmapAgree
  let hEmapPiBnd ← addCheckedThm ns "emapPiBnd" hEmapPiBnd
  let hEmapFlop ← addCheckedThm ns "emapFlop" hEmapFlop
  return { hWordHdr, hEmapDims, hOrigAVal, hMwwInPi, hMwwInSt, hEmapPiBnd, hEmapFlop
         , hRmapAgree, hPoIdxEq }

end

end Bao1xNetlist.ZeroGapMeta
