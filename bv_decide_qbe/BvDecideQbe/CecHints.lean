module

public import BvDecideQbe.CecEncode
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Untrusted `CEH2` FRAIG + Cone DPLL Hint Producer (`BvDecideQbe.CecHints`)

In-process compiled-Lean port of `test/cec/produce_cec2.py` for `CEC2` problems:
1. Runs 64-pattern bit-parallel `UInt64` AIG simulation (`simAig64`) for instant counterexample
   discovery (`OP_CEX_PI`, plus direct PI word vector for `Counterexample.lean`).
2. Builds a strashed working AIG (`WAig`) matching `cec_mk_and` 1:1, tracking simulation
   signatures to propose candidate merges `(t_w, r_w)`.
3. Refutes candidate merges with cone extraction (`stopShared := true`, retrying `false` on
   spurious cone SAT) and bounded unit-propagating DPLL (`dpllRefute`), emitting
   `OP_STRASH` + `OP_EQUIV_SAT` (`flags = 0`) on proved equivalences.
4. Folds remaining miter outputs identically to `cec_fold_miter_xor`, tries `dpllRefute` on the
   output miter (emitting `OP_CEX_PI` if a real CEX is found), and ends with `OP_OUTPUT_SAT`
   for final verification by `cec_check_bytes` (Kitten / Kissat).
-/

set_option autoImplicit false

public section

namespace BvDecideQbe

def ceh2Magic : UInt32 := 0x32484543
def cehOpStrash : UInt32 := 1
def cehOpEquivSat : UInt32 := 2
def cehOpOutputSat : UInt32 := 4
def cehOpCexPi : UInt32 := 5
def cehOpEquivSim : UInt32 := 6
def cecSimMaxCut : Nat := 12

/-- Compiled mirror of `LeanQbe.T.Examples.Cec.FraigStep` for zero-axiom kernel replay. -/
inductive FraigProofStep where
  | strash (count : Nat) (hints : Array Nat)
  | equivSat (target : Nat) (refLit : UInt32) (cone : Array Nat)
  | equivRup (target : Nat) (refLit : UInt32) (cone : Array Nat)
      (rupLemmas : Array (Array (Nat × Bool)))
  | outputSat (cone : Array Nat)
  | outputRup (cone : Array Nat) (rupLemmas : Array (Array (Nat × Bool)))
  deriving Repr, Inhabited

/-- Hint-generation output: packed `CEH2` byte buffer, optional `OP_CEX_PI` PI word assignment
(`1`-based bit `pi - 1` packed LSB-first into `UInt32` words), optional zero-axiom kernel
`FraigProofStep` certificate `(propFuel, steps)`, and diagnostic stats. -/
structure CecHintOutput where
  bytes : ByteArray
  cexWords? : Option (Array UInt32) := none
  fraigProof? : Option (Nat × Array FraigProofStep) := none
  nMerged : Nat := 0
  nSimMerged : Nat := 0
  nOps : Nat := 0
  deriving Inhabited

@[inline] private def pushU32LE (ba : ByteArray) (w : UInt32) : ByteArray :=
  (((ba.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
    (w >>> 24).toUInt8

private def encodeCeh2 (ops : Array (UInt32 × Array UInt32)) : ByteArray := Id.run do
  let mut totalWords := 2
  for (_, pl) in ops do
    totalWords := totalWords + 2 + pl.size
  let mut ba := ByteArray.emptyWithCapacity (totalWords * 4)
  ba := pushU32LE ba ceh2Magic
  ba := pushU32LE ba ops.size.toUInt32
  for (tag, pl) in ops do
    ba := pushU32LE ba tag
    ba := pushU32LE ba (4 * pl.size).toUInt32
    for w in pl do
      ba := pushU32LE ba w
  return ba

private structure SimSig where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving BEq, Hashable, Inhabited

@[inline] private def SimSig.zero : SimSig := ⟨0, 0, 0, 0⟩
@[inline] private def SimSig.not (s : SimSig) : SimSig := ⟨~~~s.w0, ~~~s.w1, ~~~s.w2, ~~~s.w3⟩
@[inline] private def SimSig.and (a b : SimSig) : SimSig :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3⟩
@[inline] private def SimSig.xor (a b : SimSig) : SimSig :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3⟩
@[inline] private def SimSig.isZero (s : SimSig) : Bool :=
  s.w0 == 0 && s.w1 == 0 && s.w2 == 0 && s.w3 == 0

@[inline] private def evalLitSig256 (vals : Array SimSig) (lit : UInt32) : SimSig :=
  let v := vals.getD (lit >>> 1).toNat SimSig.zero
  if (lit &&& 1) != 0 then v.not else v

private def simAig256 (nPi : Nat) (gates : Array (UInt32 × UInt32))
    (piPats : Array SimSig) : Array SimSig := Id.run do
  let origLen := nPi + 1 + gates.size
  let mut vals : Array SimSig := Array.emptyWithCapacity origLen
  vals := vals.push SimSig.zero
  for i in [:nPi] do
    vals := vals.push (piPats.getD i SimSig.zero)
  for (l0, l1) in gates do
    let v0 := evalLitSig256 vals l0
    let v1 := evalLitSig256 vals l1
    vals := vals.push (v0.and v1)
  return vals

private def xorshift64 (x : UInt64) : UInt64 :=
  let x1 := x ^^^ (x <<< 13)
  let x2 := x1 ^^^ (x1 >>> 7)
  x2 ^^^ (x2 <<< 17)

private def makePiPats256 (nPi : Nat) (seed : UInt64 := 0x5EED20265EED2026) : Array SimSig :=
  Id.run do
    let mut pats := Array.emptyWithCapacity nPi
    let mut x : UInt64 := if seed == 0 then 0x9E3779B97F4A7C15 else seed
    let half := max 1 (nPi / 2)
    for i in [:nPi] do
      let bitIdx := if i < half then i else i - half
      let isHi := i >= half
      x := xorshift64 (x + (i.toUInt64 + 1) * 0x9E3779B97F4A7C15)
      let x2 := xorshift64 x
      let x3 := xorshift64 x2
      let x4 := xorshift64 x3
      -- w0: structured corners + balanced random
      let mut w0 : UInt64 := x &&& 0xFFFFFFFFFFFFFF00
      w0 := w0 ||| ((1 : UInt64) <<< 1)
      if !isHi then w0 := w0 ||| ((1 : UInt64) <<< 2)
      if isHi then w0 := w0 ||| ((1 : UInt64) <<< 3)
      if bitIdx % 2 == 0 then w0 := w0 ||| ((1 : UInt64) <<< 4)
      if (bitIdx % 2 == 0) != isHi then w0 := w0 ||| ((1 : UInt64) <<< 5)
      if bitIdx % 4 < 2 then w0 := w0 ||| ((1 : UInt64) <<< 6)
      if bitIdx % 3 == 0 then w0 := w0 ||| ((1 : UInt64) <<< 7)
      w0 := w0 &&& (~~~(1 : UInt64)) -- pattern 0 = all 0s
      -- Keep 8 dense (~87.5%-ones) patterns in bits 8..15 of w0 for wide AND-tree circuits.
      w0 := (w0 &&& 0xFFFFFFFFFFFF00FF) ||| ((x2 ||| x3 ||| x4) &&& 0x000000000000FF00)
      -- w1: ~90% complementary between a and b (`a^b` propagate chains stay live!)
      let mut baseProp := x2 ^^^ ((bitIdx.toUInt64 + 1) * 0xBF58476D1CE4E5B9)
      baseProp := xorshift64 baseProp
      let flipMask : UInt64 := (x3 &&& x4 &&& (x2 >>> 3)) -- ~12.5% ones
      if isHi then baseProp := ~~~baseProp
      let w1 := baseProp ^^^ flipMask
      -- w2: 64 lower-ray propagate patterns (`p_k = 1` iff `bucket <= q`), uniquely identifying
      -- the upper endpoint `hi` of every propagate tree `P_{lo..hi}` alongside `w3`'s `lo`.
      -- w3: 64 carry-generate/propagate interval patterns breaking prefix-span collisions.
      -- Pattern `p` generates at bucket `p` (`1, 1`), propagates above `p` (`1, 0`), and
      -- kills below `p` (`0, 0`), giving every `[lo..hi]` carry window a distinct signature.
      -- When `nPi` is divisible by 3, split `w2`/`w3` into 32 2-op + 32 3-op CSA patterns.
      let (w2, w3) : UInt64 × UInt64 :=
        if nPi >= 6 && nPi % 3 == 0 then
          let b2 := min 31 ((bitIdx * 32) / half)
          let m2 : UInt64 := ((1 : UInt64) <<< (b2 + 1).toUInt64) - 1
          let ge2 : UInt64 := (0xFFFFFFFF : UInt64) <<< b2.toUInt64
          let lo2 : UInt64 := if !isHi then ge2 &&& 0xFFFFFFFF else 0
          let lo3 : UInt64 :=
            if !isHi then m2 else if i < 2 * half then (1 : UInt64) <<< b2.toUInt64 else 0
          let third := nPi / 3
          let b3 := min 31 (((i % third) * 32) / third)
          let m3 : UInt64 := ((1 : UInt64) <<< (b3 + 1).toUInt64) - 1
          let ge3 : UInt64 := ((0xFFFFFFFF : UInt64) <<< b3.toUInt64) &&& 0xFFFFFFFF
          let hi2 : UInt64 := if i < third then ge3 <<< 32 else 0
          let hi3 : UInt64 :=
            if i < third then m3 <<< 32
            else if i < 2 * third then (1 : UInt64) <<< (32 + b3).toUInt64
            else 0
          (lo2 ||| hi2, lo3 ||| hi3)
        else
          let bucket := min 63 ((bitIdx * 64) / half)
          let maskLo : UInt64 :=
            if bucket == 63 then 0xFFFFFFFFFFFFFFFF
            else ((1 : UInt64) <<< (bucket + 1).toUInt64) - 1
          let maskGe : UInt64 := 0xFFFFFFFFFFFFFFFF <<< bucket.toUInt64
          let v2 : UInt64 := if !isHi then maskGe else if i < 2 * half then 0 else x3
          let v3 : UInt64 :=
            if !isHi then maskLo
            else if i < 2 * half then (1 : UInt64) <<< bucket.toUInt64
            else x4
          (v2, v3)
      pats := pats.push ⟨w0, w1, w2, w3⟩
    return pats

private def extractCexWordsFromPat256 (nPi : Nat) (sims : Array SimSig) (pat : Nat) :
    Array UInt32 := Id.run do
  let nWords := max 1 ((nPi + 31) / 32)
  let mut ws := Array.replicate nWords (0 : UInt32)
  let lane := pat >>> 6
  let bitShift := (pat &&& 63).toUInt64
  for k in [:nPi] do
    let s := sims.getD (1 + k) SimSig.zero
    let word := match lane with
      | 0 => s.w0
      | 1 => s.w1
      | 2 => s.w2
      | _ => s.w3
    if ((word >>> bitShift) &&& 1) != 0 then
      let wIdx := k >>> 5
      let bit := (k &&& 31).toUInt32
      ws := ws.set! wIdx ((ws.getD wIdx 0) ||| (1 <<< bit))
  return ws

private def firstSetBit64 (v : UInt64) : Nat := Id.run do
  for b in [:64] do
    if ((v >>> b.toUInt64) &&& 1) != 0 then
      return b
  return 0

private def firstSetBit256 (s : SimSig) : Nat :=
  if s.w0 != 0 then firstSetBit64 s.w0
  else if s.w1 != 0 then 64 + firstSetBit64 s.w1
  else if s.w2 != 0 then 128 + firstSetBit64 s.w2
  else 192 + firstSetBit64 s.w3

private def evalSinglePattern (nPi : Nat) (gates : Array (UInt32 × UInt32))
    (ws : Array UInt32) : Array UInt8 := Id.run do
  let origLen := nPi + 1 + gates.size
  let mut vals : Array UInt8 := Array.emptyWithCapacity origLen
  vals := vals.push (0 : UInt8)
  for k in [:nPi] do
    let w := ws.getD (k >>> 5) 0
    let b := ((w >>> (k &&& 31).toUInt32) &&& 1).toUInt8
    vals := vals.push b
  for (l0, l1) in gates do
    let v0 := (vals.getD (l0 >>> 1).toNat (0 : UInt8)) ^^^ (l0 &&& 1).toUInt8
    let v1 := (vals.getD (l1 >>> 1).toNat (0 : UInt8)) ^^^ (l1 &&& 1).toUInt8
    vals := vals.push (v0 &&& v1)
  return vals

private structure WAig where
  nPi : Nat
  gates : Array (UInt32 × UInt32) := #[]
  ht : Std.HashMap UInt64 UInt32 := {}
  deriving Inhabited

@[inline] private def WAig.nLen (g : WAig) : Nat :=
  g.nPi + 1 + g.gates.size

@[inline] private def packPair64 (a b : UInt32) : UInt64 :=
  (a.toUInt64 <<< 32) ||| b.toUInt64

private def WAig.mkAndWithHint (g : WAig) (a b : UInt32) : WAig × UInt32 × Nat :=
  if a == 0 || b == 0 || a == (b ^^^ 1) then (g, 0, 0)
  else if a == 1 || a == b then (g, b, 0)
  else if b == 1 then (g, a, 0)
  else
    let (l, r) := if a > b then (b, a) else (a, b)
    let key := packPair64 l r
    match g.ht.get? key with
    | some nid => (g, nid <<< 1, nid.toNat)
    | none =>
      let nid := g.nLen.toUInt32
      let gates' := g.gates.push (l, r)
      let ht' := g.ht.insert key nid
      ({ g with gates := gates', ht := ht' }, nid <<< 1, 0)

private def WAig.mkAnd (g : WAig) (a b : UInt32) : WAig × UInt32 :=
  let (g', out, _) := g.mkAndWithHint a b
  (g', out)

private def WAig.mkAndNoHt (g : WAig) (a b : UInt32) : WAig × UInt32 :=
  if a == 0 || b == 0 || a == (b ^^^ 1) then (g, 0)
  else if a == 1 || a == b then (g, b)
  else if b == 1 then (g, a)
  else
    let (l, r) := if a > b then (b, a) else (a, b)
    let nid := g.nLen.toUInt32
    ({ g with gates := g.gates.push (l, r) }, nid <<< 1)

private def WAig.foldMiterOutsNoHt (g0 : WAig) (subst : Array UInt32)
    (outs : Array (UInt32 × UInt32)) : WAig × UInt32 := Id.run do
  let mut g := g0
  let mut acc : UInt32 := 0
  for (ol, or_) in outs do
    let sl := (subst.getD (ol >>> 1).toNat 0) ^^^ (ol &&& 1)
    let sr := (subst.getD (or_ >>> 1).toNat 0) ^^^ (or_ &&& 1)
    let (g1, p1) := g.mkAndNoHt sl sr
    let (g2, p2) := g1.mkAndNoHt (sl ^^^ 1) (sr ^^^ 1)
    let (g3, xLit) := g2.mkAndNoHt (p1 ^^^ 1) (p2 ^^^ 1)
    let (g4, nOr) := g3.mkAndNoHt (acc ^^^ 1) (xLit ^^^ 1)
    g := g4
    acc := nOr ^^^ 1
  return (g, acc)

private def WAig.mkXor (g : WAig) (a b : UInt32) : WAig × UInt32 :=
  let (g1, nab) := g.mkAnd a b
  let (g2, naNb) := g1.mkAnd (a ^^^ 1) (b ^^^ 1)
  g2.mkAnd (nab ^^^ 1) (naNb ^^^ 1)

private def WAig.mkOr (g : WAig) (a b : UInt32) : WAig × UInt32 :=
  let (g1, nand) := g.mkAnd (a ^^^ 1) (b ^^^ 1)
  (g1, nand ^^^ 1)

private def heapPush (h : Array UInt32) (v : UInt32) : Array UInt32 := Id.run do
  let mut arr := h.push v
  let mut i := arr.size - 1
  while i > 0 do
    let p := (i - 1) / 2
    if arr[p]! < arr[i]! then
      let tmp := arr[p]!
      arr := arr.set! p arr[i]!
      arr := arr.set! i tmp
      i := p
    else
      break
  return arr

private def heapPop (h : Array UInt32) : UInt32 × Array UInt32 := Id.run do
  let top := h[0]!
  let last := h.back!
  let mut arr := h.pop
  if arr.isEmpty then return (top, arr)
  arr := arr.set! 0 last
  let mut i := 0
  let n := arr.size
  while true do
    let l := 2 * i + 1
    if l >= n then break
    let r := l + 1
    let best := if r < n && arr[l]! < arr[r]! then r else l
    if arr[i]! < arr[best]! then
      let tmp := arr[i]!
      arr := arr.set! i arr[best]!
      arr := arr.set! best tmp
      i := best
    else
      break
  return (top, arr)

private def WAig.extractConeBounded (g : WAig) (r0 r1 : UInt32) (stopShared : Bool)
    (maxNodes : Nat := 512) : Option (Array UInt32) := Id.run do
  let nPi32 := g.nPi.toUInt32
  let mut tag : Std.HashMap UInt32 UInt8 := Std.HashMap.emptyWithCapacity 128
  let mut hp : Array UInt32 := #[]
  let d0 := r0 >>> 1
  if d0 > nPi32 then
    tag := tag.insert d0 1
    hp := heapPush hp d0
  if r1 > 1 then
    let d1 := r1 >>> 1
    if d1 > nPi32 then
      let prev := tag.getD d1 0
      tag := tag.insert d1 (prev ||| 2)
      if prev == 0 then
        hp := heapPush hp d1
  let mut coneDesc : Array UInt32 := #[]
  while !hp.isEmpty do
    let (nd, hp1) := heapPop hp
    hp := hp1
    let t := tag.getD nd 0
    if !(stopShared && t == 3) then
      if coneDesc.size >= maxNodes then
        return none
      coneDesc := coneDesc.push nd
      let (l0, l1) := g.gates.getD (nd.toNat - (g.nPi + 1)) (0, 0)
      let c0 := l0 >>> 1
      if c0 > nPi32 then
        let prev := tag.getD c0 0
        if (prev &&& t) != t then
          tag := tag.insert c0 (prev ||| t)
          if prev == 0 then
            hp := heapPush hp c0
      let c1 := l1 >>> 1
      if c1 > nPi32 then
        let prev := tag.getD c1 0
        if (prev &&& t) != t then
          tag := tag.insert c1 (prev ||| t)
          if prev == 0 then
            hp := heapPush hp c1
  return some coneDesc.reverse

private def WAig.extractSingleCone (g : WAig) (root : UInt32) : Array UInt32 :=
  Id.run do
    let nPi32 := g.nPi.toUInt32
    let mut vis : Std.HashSet UInt32 := {}
    let rNd := root >>> 1
    if rNd <= nPi32 then
      return #[]
    let mut stk : Array UInt32 := #[rNd]
    while !stk.isEmpty do
      let nd := stk.back!
      stk := stk.pop
      if nd > nPi32 && !vis.contains nd then
        vis := vis.insert nd
        let (l0, l1) := g.gates.getD (nd.toNat - (g.nPi + 1)) (0, 0)
        let d0 := l0 >>> 1
        let d1 := l1 >>> 1
        if d0 > nPi32 && !vis.contains d0 then stk := stk.push d0
        if d1 > nPi32 && !vis.contains d1 then stk := stk.push d1
    let mut arr := Array.emptyWithCapacity vis.size
    for x in vis do
      arr := arr.push x
    return arr.qsort (· < ·)

@[inline] private def simCutWord64 (j chunk : Nat) : UInt64 :=
  if j == 0 then 0xAAAAAAAAAAAAAAAA
  else if j == 1 then 0xCCCCCCCCCCCCCCCC
  else if j == 2 then 0xF0F0F0F0F0F0F0F0
  else if j == 3 then 0xFF00FF00FF00FF00
  else if j == 4 then 0xFFFF0000FFFF0000
  else if j == 5 then 0xFFFFFFFF00000000
  else if ((chunk >>> (j - 6)) &&& 1) != 0 then 0xFFFFFFFFFFFFFFFF
  else 0

private def sortedInsertUnique (arr : Array UInt32) (v : UInt32) : Array UInt32 := Id.run do
  for x in arr do
    if x == v then return arr
  return (arr.push v).qsort (· < ·)

/-- Extract a bounded `(cutNodes, coneNodes, purePi)` pair for `OP_EQUIV_SIM` (`k ≤ maxCut ≤ 12`),
matching `cec_sim_cut.hpp` (`extract_sim_cut_once`) and `Cec.Src.ConeSim` invariants. -/
private def WAig.extractSimCutOnce (g : WAig) (lhs rhs : UInt32) (maxCut : Nat)
    (maxCone : Nat := 192) (freezeShared : Bool := true) :
    Option (Array UInt32 × Array UInt32 × Bool) := Id.run do
  let nLen32 := g.nLen.toUInt32
  let nPi32 := g.nPi.toUInt32
  let mut sideMap : Std.HashMap UInt32 UInt8 := Std.HashMap.emptyWithCapacity 64
  let mut frontier : Array UInt32 := #[]
  let d0 := lhs >>> 1
  if d0 > 0 && d0 < nLen32 then
    sideMap := sideMap.insert d0 1
    frontier := sortedInsertUnique frontier d0
  let d1 := rhs >>> 1
  if d1 > 0 && d1 < nLen32 then
    let prev := sideMap.getD d1 0
    sideMap := sideMap.insert d1 (prev ||| 2)
    if prev == 0 then
      frontier := sortedInsertUnique frontier d1
  let mut expanded : Array UInt32 := #[]
  while true do
    if frontier.size > 64 || expanded.size >= maxCone then
      return none
    let mut pick? : Option Nat := none
    let mut idx := frontier.size
    while idx > 0 do
      idx := idx - 1
      let nd := frontier[idx]!
      if nd <= nPi32 then
        break
      if !freezeShared || sideMap.getD nd 0 != 3 then
        pick? := some idx
        break
    let some pick := pick? | break
    let nd := frontier[pick]!
    let side := sideMap.getD nd 0
    frontier := frontier.eraseIdxIfInBounds pick
    expanded := expanded.push nd
    let (l0, l1) := g.gates.getD (nd.toNat - (g.nPi + 1)) (0, 0)
    for cNd in #[l0 >>> 1, l1 >>> 1] do
      if cNd > 0 && cNd < nLen32 then
        let prev := sideMap.getD cNd 0
        sideMap := sideMap.insert cNd (prev ||| side)
        if prev == 0 then
          frontier := sortedInsertUnique frontier cNd
  if frontier.size > maxCut || frontier.size > cecSimMaxCut then
    return none
  let nv := 1 + frontier.size + expanded.size
  if nv > g.nLen || nv > 256 then
    return none
  let nChunks := if frontier.size <= 6 then 1 else 1 <<< (frontier.size - 6)
  if expanded.size * nChunks > 16384 then
    return none
  let cone := expanded.reverse
  let purePi := frontier.isEmpty || frontier.back! <= nPi32
  return some (frontier, cone, purePi)

private inductive SimCutOut where
  | unknown
  | proved (cut cone : Array UInt32)
  | cexPi (ws : Array UInt32)

/-- Exhaustive 64-bit truth-table cut prover (`L=4` fast path first, escalating to `k ≤ 12`),
matching `cec_check_equiv_sim` (`OP_EQUIV_SIM = 6`) bit-for-bit. -/
private def verifyEquivSim (g : WAig) (lhs rhs : UInt32) (maxCut : Nat := cecSimMaxCut) :
    SimCutOut := Id.run do
  let capCut := min maxCut cecSimMaxCut
  if capCut == 0 then return .unknown
  -- Prioritize general `L = 4` cuts (`1` chunk, tiny cone) before wider `k ≤ 12` cuts.
  let tiers : Array (Nat × Nat × Bool) :=
    if capCut <= 4 then #[(capCut, 64, true), (capCut, 64, false)]
    else #[(4, 64, true), (4, 64, false), (capCut, 192, true), (capCut, 192, false)]
  for (cutLim, coneLim, freezeShared) in tiers do
    if let some (cut, cone, purePi) := g.extractSimCutOnce lhs rhs cutLim coneLim freezeShared then
      let nCut := cut.size
      let nCone := cone.size
      let mut n2l : Std.HashMap UInt32 Nat := Std.HashMap.emptyWithCapacity (1 + nCut + nCone)
      n2l := n2l.insert 0 0
      for h : j in [:nCut] do
        n2l := n2l.insert cut[j] (1 + j)
      for h : i in [:nCone] do
        n2l := n2l.insert cone[i] (1 + nCut + i)
      if n2l.contains (lhs >>> 1) && n2l.contains (rhs >>> 1) then
        let ml : UInt64 := if (lhs &&& 1) != 0 then 0xFFFFFFFFFFFFFFFF else 0
        let mr : UInt64 := if (rhs &&& 1) != 0 then 0xFFFFFFFFFFFFFFFF else 0
        let nChunks := if nCut <= 6 then 1 else 1 <<< (nCut - 6)
        let mut allEq := true
        let mut cexChunk : Nat := 0
        let mut cexDiff : UInt64 := 0
        for c in [:nChunks] do
          let mut vals : Array UInt64 := Array.emptyWithCapacity (1 + nCut + nCone)
          vals := vals.push 0
          for j in [:nCut] do
            vals := vals.push (simCutWord64 j c)
          for h : i in [:nCone] do
            let nd := cone[i]
            let (l0, l1) := g.gates.getD (nd.toNat - (g.nPi + 1)) (0, 0)
            let m0 : UInt64 := if (l0 &&& 1) != 0 then 0xFFFFFFFFFFFFFFFF else 0
            let m1 : UInt64 := if (l1 &&& 1) != 0 then 0xFFFFFFFFFFFFFFFF else 0
            let v0 := vals[n2l.getD (l0 >>> 1) 0]! ^^^ m0
            let v1 := vals[n2l.getD (l1 >>> 1) 0]! ^^^ m1
            vals := vals.push (v0 &&& v1)
          let vl := vals[n2l.getD (lhs >>> 1) 0]! ^^^ ml
          let vr := vals[n2l.getD (rhs >>> 1) 0]! ^^^ mr
          let diff := vl ^^^ vr
          if diff != 0 then
            allEq := false
            cexChunk := c
            cexDiff := diff
            break
        if allEq then
          return .proved cut cone
        else if purePi then
          let bit := firstSetBit64 cexDiff
          let nWords := max 1 ((g.nPi + 31) / 32)
          let mut ws := Array.replicate nWords (0 : UInt32)
          for h : j in [:nCut] do
            let nd := cut[j]
            if nd >= 1 && nd.toNat <= g.nPi then
              if ((simCutWord64 j cexChunk >>> bit.toUInt64) &&& 1) != 0 then
                let k := nd.toNat - 1
                ws := ws.set! (k >>> 5) ((ws.getD (k >>> 5) 0) ||| (1 <<< (k &&& 31).toUInt32))
          return .cexPi ws
  return .unknown

private inductive DpllRes where
  | unsat (rupLemmas : Array (Array (Nat × Bool)))
  | sat (model : Array (UInt32 × Bool))
  | unknown
  deriving Inhabited

private def dpllRefute (g : WAig) (cone : Array UInt32) (lhs rhs : UInt32)
    (budget : Nat := 400) : DpllRes := Id.run do
  if lhs == rhs then return .unsat #[]
  if lhs == (rhs ^^^ 1) then return .sat #[]
  let mut vmap : Std.HashMap UInt32 Nat := Std.HashMap.emptyWithCapacity (cone.size * 2 + 4)
  let mut revNode : Array UInt32 := Array.emptyWithCapacity (cone.size * 2 + 4)
  for nd in cone do
    let id := revNode.size
    vmap := vmap.insert nd id
    revNode := revNode.push nd
  let getVar (vm : Std.HashMap UInt32 Nat) (rn : Array UInt32) (lit : UInt32) :
      Std.HashMap UInt32 Nat × Array UInt32 × Nat :=
    let nd := lit >>> 1
    match vm.get? nd with
    | some idx => (vm, rn, (idx <<< 1) ||| (lit &&& 1).toNat)
    | none =>
      let idx := rn.size
      (vm.insert nd idx, rn.push nd, (idx <<< 1) ||| (lit &&& 1).toNat)
  let mut clauses : Array (Array Nat) := Array.emptyWithCapacity (cone.size * 3 + 4)
  for nd in cone do
    let (l0, l1) := g.gates.getD (nd.toNat - (g.nPi + 1)) (0, 0)
    let vo := (vmap.getD nd 0) <<< 1
    let (vm1, rn1, va) := getVar vmap revNode l0
    let (vm2, rn2, vb) := getVar vm1 rn1 l1
    vmap := vm2
    revNode := rn2
    clauses := clauses.push #[vo ^^^ 1, va]
    clauses := clauses.push #[vo ^^^ 1, vb]
    clauses := clauses.push #[vo, va ^^^ 1, vb ^^^ 1]
  let (vm3, rn3, tl) := getVar vmap revNode lhs
  vmap := vm3
  revNode := rn3
  if rhs <= 1 then
    clauses := clauses.push #[tl ^^^ (rhs &&& 1).toNat]
  else
    let (vm4, rn4, rl) := getVar vmap revNode rhs
    vmap := vm4
    revNode := rn4
    clauses := clauses.push #[tl, rl]
    clauses := clauses.push #[tl ^^^ 1, rl ^^^ 1]
  let nConeVars := cone.size
  let nv := revNode.size
  let mut watch : Array (Array Nat) := Array.replicate (2 * nv) #[]
  let mut val : Array Int := Array.replicate nv (-1)
  let mut phase : Array Nat := Array.replicate nv 0
  let mut level : Array Nat := Array.replicate nv 0
  let mut reason : Array Int := Array.replicate nv (-1)
  let mut act : Array Nat := Array.ofFn fun (i : Fin nv) =>
    if i.val < nConeVars then 4 + i.val else 1
  let mut trail : Array Nat := Array.emptyWithCapacity nv
  let mut lim : Array Nat := #[]
  let mut q : Array Nat := #[]
  let mut dl : Nat := 0
  let mut initConflict := false
  for ci in [:clauses.size] do
    let cl := clauses[ci]!
    if cl.size == 1 then
      let lit := cl[0]!
      let vr := lit >>> 1
      let pol : Int := if (lit &&& 1) != 0 then 0 else 1
      let cur := val[vr]!
      if cur >= 0 then
        if cur != pol then
          initConflict := true
          break
      else
        val := val.set! vr pol
        level := level.set! vr 0
        reason := reason.set! vr (-1)
        trail := trail.push lit
        q := q.push lit
    else if cl.size >= 2 then
      watch := watch.set! cl[0]! (watch[cl[0]!]!.push ci)
      watch := watch.set! cl[1]! (watch[cl[1]!]!.push ci)
  if initConflict then return .unsat #[#[]]
  let evalLit (v : Array Int) (lit : Nat) : Int :=
    let xv := v[lit >>> 1]!
    if xv < 0 then -1 else if (lit &&& 1) != 0 then 1 - xv else xv
  let mut conflicts := 0
  let mut rupLemmas : Array (Array (Nat × Bool)) := #[]
  while true do
    -- Unit propagation loop using 2-watched literals.
    let mut head := 0
    let mut conflCi : Option Nat := none
    while head < q.size && conflCi.isNone do
      let tLit := q[head]!
      head := head + 1
      let fLit := tLit ^^^ 1
      let ws := watch[fLit]!
      watch := watch.set! fLit #[]
      let mut wi := 0
      while wi < ws.size do
        let ci := ws[wi]!
        wi := wi + 1
        let mut cl := clauses[ci]!
        if cl[0]! == fLit then
          let tmp := cl[1]!
          cl := cl.set! 1 fLit
          cl := cl.set! 0 tmp
          clauses := clauses.set! ci cl
        let first := cl[0]!
        if evalLit val first == 1 then
          watch := watch.set! fLit (watch[fLit]!.push ci)
        else
          let mut found := false
          for k in [2 : cl.size] do
            if evalLit val cl[k]! != 0 then
              let repl := cl[k]!
              cl := cl.set! k fLit
              cl := cl.set! 1 repl
              clauses := clauses.set! ci cl
              watch := watch.set! repl (watch[repl]!.push ci)
              found := true
              break
          if !found then
            watch := watch.set! fLit (watch[fLit]!.push ci)
            let fv := evalLit val first
            if fv == 0 then
              conflCi := some ci
              -- Preserve remaining watches for fLit before handling conflict.
              while wi < ws.size do
                watch := watch.set! fLit (watch[fLit]!.push ws[wi]!)
                wi := wi + 1
              break
            else if fv < 0 then
              let fvr := first >>> 1
              let fpol : Int := if (first &&& 1) != 0 then 0 else 1
              val := val.set! fvr fpol
              level := level.set! fvr dl
              reason := reason.set! fvr (Int.ofNat ci)
              trail := trail.push first
              q := q.push first
    q := #[]
    if let some ci := conflCi then
      if dl == 0 then return .unsat (rupLemmas.push #[])
      conflicts := conflicts + 1
      if conflicts > budget then return .unknown
      -- 1-UIP conflict analysis + non-chronological backjumping.
      let mut seen := Array.replicate nv false
      let mut cnt : Nat := 0
      let mut learnt : Array Nat := #[0]
      for x in clauses[ci]! do
        let xv := x >>> 1
        if !seen[xv]! then
          seen := seen.set! xv true
          act := act.set! xv (act[xv]! + 1)
          if level[xv]! == dl then
            cnt := cnt + 1
          else if level[xv]! > 0 then
            learnt := learnt.push x
      let mut ti := trail.size
      while ti > 0 do
        ti := ti - 1
        let p := trail[ti]!
        let pv := p >>> 1
        if seen[pv]! then
          seen := seen.set! pv false
          cnt := cnt - 1
          if cnt == 0 then
            learnt := learnt.set! 0 (p ^^^ 1)
            break
          let rci := reason[pv]!
          if rci >= 0 then
            for x in clauses[rci.toNat]! do
              let xv := x >>> 1
              if xv != pv && !seen[xv]! then
                seen := seen.set! xv true
                act := act.set! xv (act[xv]! + 1)
                if level[xv]! == dl then
                  cnt := cnt + 1
                else if level[xv]! > 0 then
                  learnt := learnt.push x
      let mut btLvl := 0
      let mut maxIdx := 1
      for k in [1 : learnt.size] do
        let l := level[learnt[k]! >>> 1]!
        if l > btLvl then
          btLvl := l
          maxIdx := k
      if learnt.size >= 2 && maxIdx != 1 then
        let tmp := learnt[1]!
        learnt := learnt.set! 1 learnt[maxIdx]!
        learnt := learnt.set! maxIdx tmp
      let mark := lim[btLvl]!
      while trail.size > mark do
        let p := trail.back!
        trail := trail.pop
        let pv := p >>> 1
        phase := phase.set! pv (p &&& 1)
        val := val.set! pv (-1)
        reason := reason.set! pv (-1)
      lim := lim.extract 0 btLvl
      dl := btLvl
      let uipLit := learnt[0]!
      let uipVr := uipLit >>> 1
      let uipPol : Int := if (uipLit &&& 1) != 0 then 0 else 1
      let rupCl := learnt.map fun lit => (revNode[lit >>> 1]!.toNat, (lit &&& 1) == 0)
      rupLemmas := rupLemmas.push rupCl
      let mut newRsn : Int := -1
      if learnt.size >= 2 then
        let nci := clauses.size
        clauses := clauses.push learnt
        watch := watch.set! learnt[0]! (watch[learnt[0]!]!.push nci)
        watch := watch.set! learnt[1]! (watch[learnt[1]!]!.push nci)
        newRsn := Int.ofNat nci
      val := val.set! uipVr uipPol
      level := level.set! uipVr dl
      reason := reason.set! uipVr newRsn
      trail := trail.push uipLit
      q := q.push uipLit
    else
      -- Pick highest-activity unassigned variable (with phase saving).
      let mut bestVr : Option Nat := none
      let mut bestAct : Nat := 0
      for vr in [:nv] do
        if val[vr]! < 0 then
          let a := act[vr]!
          if bestVr.isNone || a > bestAct then
            bestVr := some vr
            bestAct := a
      match bestVr with
      | none =>
        let mut out : Array (UInt32 × Bool) := #[]
        for h : idx in [:revNode.size] do
          let nd := revNode[idx]
          if nd >= 1 && nd.toNat <= g.nPi then
            let av := val.getD idx (-1)
            if av >= 0 then
              out := out.push (nd, av == 1)
        return .sat out
      | some vr =>
        lim := lim.push trail.size
        dl := dl + 1
        let dLit := (vr <<< 1) ||| phase[vr]!
        let dPol : Int := if (dLit &&& 1) != 0 then 0 else 1
        val := val.set! vr dPol
        level := level.set! vr dl
        reason := reason.set! vr (-1)
        trail := trail.push dLit
        q := q.push dLit
  return .unknown

private def fastAssignClause (v : Nat) (val : Bool) (cl : List (Nat × Bool)) :
    Option (List (Nat × Bool)) :=
  if cl.any (fun l => l.1 == v && l.2 == val) then none
  else some (cl.filter fun l => !(l.1 == v && l.2 == !val))

private def fastAssignClauses (v : Nat) (val : Bool) (cs : List (List (Nat × Bool))) :
    List (List (Nat × Bool)) :=
  cs.filterMap (fastAssignClause v val)

private def fastFindUnit : List (List (Nat × Bool)) → Option (Nat × Bool)
  | [] => none
  | [lit] :: _ => some lit
  | _ :: rest => fastFindUnit rest

private def fastUpRefute : Nat → List (List (Nat × Bool)) → Bool
  | 0, cs => cs.any List.isEmpty
  | fuel + 1, cs =>
    if cs.any List.isEmpty then true
    else
      match fastFindUnit cs with
      | some (v, val) => fastUpRefute fuel (fastAssignClauses v val cs)
      | none => false

private def fastAssumeFalse :
    List (List (Nat × Bool)) → List (Nat × Bool) → List (List (Nat × Bool))
  | cs, [] => cs
  | cs, (v, val) :: rest => fastAssumeFalse (fastAssignClauses v (!val) cs) rest

private def fastRupRefute (propFuel : Nat) :
    List (List (Nat × Bool)) → List (List (Nat × Bool)) → Bool
  | cs, [] => cs.any List.isEmpty
  | cs, lem :: rest =>
    fastUpRefute propFuel (fastAssumeFalse cs lem) &&
      fastRupRefute propFuel (lem :: cs) rest

private def fastPosLit (l : UInt32) : Nat × Bool := ((l >>> 1).toNat, (l &&& 1) == 0)
private def fastNegLit (l : UInt32) : Nat × Bool := ((l >>> 1).toNat, (l &&& 1) != 0)

private def fastConeClauses (nPi : Nat) (newGates : Array (UInt32 × UInt32)) :
    List Nat → Option (List (List (Nat × Bool)))
  | [] => some [[(0, false)]]
  | nd :: rest =>
    if nPi < nd && nd < nPi + 1 + newGates.size then
      let (l0, l1) := newGates[nd - (nPi + 1)]!
      (fastConeClauses nPi newGates rest).map fun cs =>
        [(nd, false), fastPosLit l0] ::
          [(nd, false), fastPosLit l1] ::
          [(nd, true), fastNegLit l0, fastNegLit l1] :: cs
    else
      none

/-- Compiled pre-flight validator mirroring `Cec.verifyCecFraig` so `fraigProof?` is emitted
only when `Eq.refl true` is guaranteed to hold in the kernel. -/
private def checkFraigProofFast (propFuel : Nat) (prob : CecProbData)
    (steps : Array FraigProofStep) : Bool := Id.run do
  let nPi := prob.nPi
  let origLen := nPi + 1 + prob.gates.size
  let mut newGates : Array (UInt32 × UInt32) := Array.emptyWithCapacity (prob.gates.size + 64)
  let mut subst : Array UInt32 := Array.ofFn fun i : Fin origLen =>
    if i.val == 0 || i.val > nPi then 0 else UInt32.ofNat (2 * i.val)
  let mut cur := nPi + 1
  let mut outOk := false
  let substNode (sub : Array UInt32) (nd : Nat) : UInt32 :=
    if nd == 0 then 0 else if nd <= nPi then UInt32.ofNat (2 * nd) else sub.getD nd 0
  let substLit (sub : Array UInt32) (l : UInt32) : UInt32 :=
    (substNode sub (l >>> 1).toNat) ^^^ (l &&& 1)
  let mkAndStep (ng : Array (UInt32 × UInt32)) (lhs rhs : UInt32) (hint : Nat) :
      Option (Array (UInt32 × UInt32) × UInt32) :=
    if lhs == 0 || rhs == 0 then some (ng, 0)
    else if lhs == 1 then some (ng, rhs)
    else if rhs == 1 then some (ng, lhs)
    else if lhs == rhs then some (ng, lhs)
    else if lhs == (rhs ^^^ 1) then some (ng, 0)
    else
      let (l, r) := if lhs > rhs then (rhs, lhs) else (lhs, rhs)
      if nPi < hint && hint < nPi + 1 + ng.size then
        let (gl, gr) := ng[hint - (nPi + 1)]!
        if gl == l && gr == r then some (ng, UInt32.ofNat (2 * hint))
        else
          let nid := nPi + 1 + ng.size
          if nid < aigerMaxM then some (ng.push (l, r), UInt32.ofNat (2 * nid)) else none
      else
        let nid := nPi + 1 + ng.size
        if nid < aigerMaxM then some (ng.push (l, r), UInt32.ofNat (2 * nid)) else none
  for step in steps do
    if outOk then return false
    match step with
    | .strash count hints =>
      for k in [:count] do
        if cur >= origLen then return false
        let (g0, g1) := prob.gates[cur - (nPi + 1)]!
        let s0 := substLit subst g0
        let s1 := substLit subst g1
        let h := hints.getD k 0
        let some (ng', outLit) := mkAndStep newGates s0 s1 h | return false
        newGates := ng'
        subst := subst.set! cur outLit
        cur := cur + 1
    | .equivRup target refLit cone rupLemmas =>
      if !(nPi < target && target < cur && (refLit >>> 1).toNat < nPi + 1 + newGates.size) then
        return false
      let tLit := substNode subst target
      if tLit != refLit then
        let some cs := fastConeClauses nPi newGates cone.toList | return false
        let xorCs := [fastPosLit tLit, fastPosLit refLit] ::
          [fastNegLit tLit, fastNegLit refLit] :: cs
        let lems := (rupLemmas.map Array.toList).toList
        if !fastRupRefute propFuel xorCs lems then return false
      subst := subst.set! target refLit
    | .outputSat _ =>
      if cur != origLen then return false
      let mut ng := newGates
      let mut root : UInt32 := 0
      for (ol, or_) in prob.outs do
        let sl := substLit subst ol
        let sr := substLit subst or_
        let some (ng1, p1) := mkAndStep ng sl sr 0 | return false
        let some (ng2, p2) := mkAndStep ng1 (sl ^^^ 1) (sr ^^^ 1) 0 | return false
        let some (ng3, xLit) := mkAndStep ng2 (p1 ^^^ 1) (p2 ^^^ 1) 0 | return false
        let some (ng4, nOr) := mkAndStep ng3 (root ^^^ 1) (xLit ^^^ 1) 0 | return false
        ng := ng4
        root := nOr ^^^ 1
      if root != 0 then return false
      newGates := ng
      outOk := true
    | .outputRup cone rupLemmas =>
      if cur != origLen then return false
      let mut ng := newGates
      let mut root : UInt32 := 0
      for (ol, or_) in prob.outs do
        let sl := substLit subst ol
        let sr := substLit subst or_
        let some (ng1, p1) := mkAndStep ng sl sr 0 | return false
        let some (ng2, p2) := mkAndStep ng1 (sl ^^^ 1) (sr ^^^ 1) 0 | return false
        let some (ng3, xLit) := mkAndStep ng2 (p1 ^^^ 1) (p2 ^^^ 1) 0 | return false
        let some (ng4, nOr) := mkAndStep ng3 (root ^^^ 1) (xLit ^^^ 1) 0 | return false
        ng := ng4
        root := nOr ^^^ 1
      if root != 0 then
        let some cs := fastConeClauses nPi ng cone.toList | return false
        let lems := (rupLemmas.map Array.toList).toList
        if !fastRupRefute propFuel ([fastPosLit root] :: cs) lems then return false
      newGates := ng
      outOk := true
    | .equivSat .. => return false
  return outOk

/-- Generate untrusted `CEH2` hints (`OP_STRASH`, `OP_EQUIV_SAT`, `OP_OUTPUT_SAT`, `OP_CEX_PI`)
matching `produce_cec2.py` (`fraig` mode) for `prob : CecProbData`. -/
def produceCec2Hints (prob : CecProbData) (maxTotalConeWork : Nat := 1000000) : CecHintOutput :=
  Id.run do
    let nPi := prob.nPi
    let gates := prob.gates
    let outs := prob.outs
    let origLen := nPi + 1 + gates.size
    let piPats := makePiPats256 nPi
    let sims := simAig256 nPi gates piPats
    for (ol, or_) in outs do
      let diff := (evalLitSig256 sims ol).xor (evalLitSig256 sims or_)
      if !diff.isZero then
        let pat := firstSetBit256 diff
        let ws := extractCexWordsFromPat256 nPi sims pat
        let bytes := encodeCeh2 #[(cehOpCexPi, #[ws.size.toUInt32] ++ ws)]
        return { bytes := bytes, cexWords? := some ws, nMerged := 0, nOps := 1 }
    let mut waig : WAig := {
      nPi := nPi
      gates := Array.emptyWithCapacity (gates.size + 4 * outs.size)
      ht := Std.HashMap.emptyWithCapacity (gates.size * 2)
    }
    let mut subst : Array UInt32 := Array.emptyWithCapacity origLen
    subst := subst.push 0
    for i in [1 : nPi + 1] do
      subst := subst.push (2 * i).toUInt32
    for _ in [:gates.size] do
      subst := subst.push 0
    let mut ops : Array (UInt32 × Array UInt32) := #[]
    let mut sigMap : Std.HashMap SimSig (Array UInt32) :=
      Std.HashMap.emptyWithCapacity origLen
    sigMap := sigMap.insert SimSig.zero #[0]
    for i in [1 : nPi + 1] do
      let sg := sims.getD i SimSig.zero
      let pol := (sg.w0 &&& 1).toUInt32
      let key := if pol != 0 then sg.not else sg
      let lit := (2 * i).toUInt32 ^^^ pol
      let prev := sigMap.getD key #[]
      if prev.size < 8 && !prev.contains lit then
        sigMap := sigMap.insert key (prev.push lit)
    let mut cur := nPi + 1
    let mut mergedCount := 0
    let mut simMergedCount := 0
    let mut totalWork := 0
    let mut satFails : Std.HashMap UInt32 Nat := {}
    let mut pendingHints : Array Nat := #[]
    let mut proofSteps : Array FraigProofStep := #[]
    let mut maxConeSz : Nat := 16
    let mut canFraigProof : Bool := gates.size <= 512
    for h : gIdx in [:gates.size] do
      let g := nPi + 1 + gIdx
      let (l0, l1) := gates[gIdx]
      let sub0 := (subst.getD (l0 >>> 1).toNat 0) ^^^ (l0 &&& 1)
      let sub1 := (subst.getD (l1 >>> 1).toNat 0) ^^^ (l1 &&& 1)
      let (w1, tw, hintG) := waig.mkAndWithHint sub0 sub1
      waig := w1
      subst := subst.set! g tw
      if canFraigProof then
        pendingHints := pendingHints.push hintG
      let sg := sims.getD g SimSig.zero
      let sgPol := (sg.w0 &&& 1).toUInt32
      let key := if sgPol != 0 then sg.not else sg
      let normTw := tw ^^^ sgPol
      let cands := sigMap.getD key #[]
      let mut merged := cands.contains normTw
      if !merged && totalWork < maxTotalConeWork then
        for br in cands do
          if !merged && totalWork < maxTotalConeWork then
            let rw := br ^^^ sgPol
            if rw != tw && satFails.getD (rw >>> 1) 0 < 12 then
              match verifyEquivSim waig tw rw cecSimMaxCut with
              | .proved cut cone =>
                totalWork := totalWork + cut.size + cone.size + 1
                if cur < g + 1 then
                  ops := ops.push (cehOpStrash, #[(g + 1).toUInt32])
                  if canFraigProof then
                    proofSteps := proofSteps.push (.strash pendingHints.size pendingHints)
                    pendingHints := #[]
                  cur := g + 1
                ops := ops.push (cehOpEquivSim,
                  #[g.toUInt32, rw, 0, cut.size.toUInt32, cone.size.toUInt32] ++ cut ++ cone)
                if canFraigProof then
                  match dpllRefute waig cone tw rw 800 with
                  | .unsat rupLems =>
                    if cone.size > maxConeSz then maxConeSz := cone.size
                    proofSteps := proofSteps.push (.equivRup g rw (cone.map UInt32.toNat) rupLems)
                  | _ =>
                    let mut simOk := false
                    if let some fbCone := waig.extractConeBounded tw rw false 512 then
                      if let .unsat rupLems := dpllRefute waig fbCone tw rw 800 then
                        if fbCone.size > maxConeSz then maxConeSz := fbCone.size
                        proofSteps := proofSteps.push
                          (.equivRup g rw (fbCone.map UInt32.toNat) rupLems)
                        simOk := true
                    if !simOk then canFraigProof := false
                subst := subst.set! g rw
                merged := true
                mergedCount := mergedCount + 1
                simMergedCount := simMergedCount + 1
              | .cexPi _ =>
                satFails := satFails.insert (rw >>> 1) (satFails.getD (rw >>> 1) 0 + 1)
              | .unknown =>
                if let some cone1 := waig.extractConeBounded tw rw true 1024 then
                  totalWork := totalWork + cone1.size + 1
                  let mut st := dpllRefute waig cone1 tw rw 2500
                  let mut cone := cone1
                  if let .sat _ := st then
                    if let some cone2 := waig.extractConeBounded tw rw false 1024 then
                      totalWork := totalWork + cone2.size + 1
                      cone := cone2
                      st := dpllRefute waig cone2 tw rw 2500
                    else
                      st := .unknown
                  match st with
                  | .unsat rupLems =>
                    if cur < g + 1 then
                      ops := ops.push (cehOpStrash, #[(g + 1).toUInt32])
                      if canFraigProof then
                        proofSteps := proofSteps.push (.strash pendingHints.size pendingHints)
                        pendingHints := #[]
                      cur := g + 1
                    ops := ops.push (cehOpEquivSat,
                      #[g.toUInt32, rw, 0, cone.size.toUInt32] ++ cone)
                    if canFraigProof then
                      if cone.size > maxConeSz then maxConeSz := cone.size
                      proofSteps := proofSteps.push
                        (.equivRup g rw (cone.map UInt32.toNat) rupLems)
                    subst := subst.set! g rw
                    merged := true
                    mergedCount := mergedCount + 1
                  | .sat _ =>
                    satFails := satFails.insert (rw >>> 1) (satFails.getD (rw >>> 1) 0 + 1)
                  | .unknown => pure ()
                else
                  totalWork := totalWork + 64
      if !merged && cands.size < 8 then
        sigMap := sigMap.insert key (cands.push normTw)
    if cur < origLen then
      ops := ops.push (cehOpStrash, #[origLen.toUInt32])
      if canFraigProof then
        proofSteps := proofSteps.push (.strash pendingHints.size pendingHints)
        pendingHints := #[]
    let waigAfterSweep := waig
    let mut acc : UInt32 := 0
    for (ol, or_) in outs do
      let nl := (subst.getD (ol >>> 1).toNat 0) ^^^ (ol &&& 1)
      let nr := (subst.getD (or_ >>> 1).toNat 0) ^^^ (or_ &&& 1)
      let (w1, x) := waig.mkXor nl nr
      let (w2, acc') := w1.mkOr acc x
      waig := w2
      acc := acc'
    let buildVerifiedFraigProof : Unit → Option (Nat × Array FraigProofStep) := fun () => Id.run do
      if !canFraigProof || prob.gates.size > 512 then return none
      let (waigNoHt, rootNoHt) := waigAfterSweep.foldMiterOutsNoHt subst outs
      let mut steps := proofSteps
      let mut maxC := maxConeSz
      if rootNoHt == 0 then
        steps := steps.push (.outputSat #[])
      else
        let cNoHt := waigNoHt.extractSingleCone rootNoHt
        if cNoHt.size > 4096 then return none
        if cNoHt.size > maxC then maxC := cNoHt.size
        match dpllRefute waigNoHt cNoHt rootNoHt 0 800 with
        | .unsat rupLems =>
          steps := steps.push (.outputRup (cNoHt.map UInt32.toNat) rupLems)
        | _ => return none
      let propFuel := max 32 (maxC * 3 + 16)
      if checkFraigProofFast propFuel prob steps then
        return some (propFuel, steps)
      else
        return none
    if acc == 0 then
      ops := ops.push (cehOpOutputSat, #[0])
      return {
        bytes := encodeCeh2 ops
        cexWords? := none
        fraigProof? := buildVerifiedFraigProof ()
        nMerged := mergedCount
        nSimMerged := simMergedCount
        nOps := ops.size
      }
    let outCone := waig.extractSingleCone acc
    if outCone.size <= 32768 then
      let outBudget := if outCone.size <= 2048 then 800 else 250
      if let .sat model := dpllRefute waig outCone acc 0 outBudget then
        let nWords := max 1 ((nPi + 31) / 32)
        let mut ws := Array.replicate nWords (0 : UInt32)
        for (nd, b) in model do
          if b && nd >= 1 && nd.toNat <= nPi then
            let k := nd.toNat - 1
            ws := ws.set! (k >>> 5) ((ws.getD (k >>> 5) 0) ||| (1 <<< (k &&& 31).toUInt32))
        let ev := evalSinglePattern nPi gates ws
        let mut isRealCex := false
        for (ol, or_) in outs do
          let vl := (ev.getD (ol >>> 1).toNat 0) ^^^ (ol &&& 1).toUInt8
          let vr := (ev.getD (or_ >>> 1).toNat 0) ^^^ (or_ &&& 1).toUInt8
          if vl != vr then
            isRealCex := true
            break
        if isRealCex then
          let bytes := encodeCeh2 #[(cehOpCexPi, #[ws.size.toUInt32] ++ ws)]
          return { bytes := bytes, cexWords? := some ws, nMerged := 0, nOps := 1 }
    ops := ops.push (cehOpOutputSat, #[outCone.size.toUInt32] ++ outCone)
    return {
      bytes := encodeCeh2 ops
      cexWords? := none
      fraigProof? := buildVerifiedFraigProof ()
      nMerged := mergedCount
      nSimMerged := simMergedCount
      nOps := ops.size
    }

end BvDecideQbe
