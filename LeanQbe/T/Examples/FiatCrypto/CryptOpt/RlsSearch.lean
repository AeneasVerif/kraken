module

public import LeanQbe.T.Examples.FiatCrypto.CryptOpt.SchedulePerm
public import LeanQbe.T.MainFlat
public import LeanQbe.T.MainHints

/-!
# CryptOpt-Style `[H1]` Random Local Search & Hardware Cycle Evaluator (`RlsSearch`)

Untrusted `[H1]` schedule-permutation optimizer and multi-tier cost evaluator for straight-line
cryptographic SSA kernels (`0` TCB footprint: every emitted `SchedPerm` is validated by the pure
kernel checker `SchedulePerm.checkSchedPerm` and proved sound via `applySchedPerm_sound`):

1. **Data-Dependency DAG & Seed Schedulers (`SchedDag`):** Extracts the maximal straight-line
   `LetOrLoad` window from `TFlatFn`, computes exact value-level predecessor/successor edges,
   GPR vs `.bool` carry-flag definitions/uses, tail liveness, and critical-path heights, and
   provides lazy-load min-register-pressure and critical-path seed schedules.
2. **Valid Topological RLS Mutations:** CryptOpt dependency-window single-node moves, coupled
   producer-consumer block-moves (`addr -> load`, `umulw -> addc`), independent adjacent swaps,
   and multi-step plateau-escaping burst mutations.
3. **Four-Tier Cost Model:**
   - Tier 1: `O(k)` static GPR live-pressure, carry-flag web pressure, and superscalar latency
     scoreboard makespan (`evalStaticCost`).
   - Tier 2: Target-parametric `Spill.hints` + `compileFlatFn` exact spill slots, spill load/store
     moves, callee-saved count, directive count, and `.text` byte count (`evalBackendCost`).
   - Tier 3: `llvm-mca` microarchitectural cycle / throughput simulator (`evalLlvmMca`).
   - Tier 4: Live x86-64 serialized `rdtscp` CryptOpt-style 31-batch randomly interleaved A/B
     hardware cycle benchmark with 64-vector output parity check (`benchmarkPairRdtscp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.CryptOpt

open LeanQbe.T

public section

/-! ## 1. Deterministic SplitMix64 PRNG -/

/-- Pure deterministic 64-bit SplitMix64 PRNG state for reproducible RLS runs. -/
structure RlsRng where
  state : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Advance `RlsRng` and produce a uniformly mixed `UInt64`. -/
def RlsRng.next (rng : RlsRng) : UInt64 × RlsRng :=
  let s' := rng.state + 0x9e3779b97f4a7c15
  let z1 := (s' ^^^ (s' >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  (z2 ^^^ (z2 >>> 31), ⟨s'⟩)

/-- Sample a `Nat` in `[0, bound)` (`0` when `bound == 0`). -/
def RlsRng.nextNat (rng : RlsRng) (bound : Nat) : Nat × RlsRng :=
  let (w, rng') := rng.next
  if bound == 0 then (0, rng') else (w.toNat % bound, rng')

/-! ## 2. Straight-Line Dependency DAG Extraction -/

def argUsedLvls {t : Ty} : Arg K t → List (Ty × Nat)
  | .var lvl => [(t, lvl)]
  | .imm _ => []

def argsUsedLvls : {ts : List Ty} → Tup (Arg K) ts → List (Ty × Nat)
  | [], () => []
  | _ :: _, (a, as) => argUsedLvls a ++ argsUsedLvls as

/-- Typed canonical levels referenced by a `SchedNode`. -/
def SchedNode.usedTypedLvls : SchedNode → List (Ty × Nat)
  | .letOp op => argsUsedLvls op.args
  | .loadOp _ a => argUsedLvls a

/-- Estimated execution latency (cycles) for critical-path and scoreboard modeling. -/
def SchedNode.estLatency : SchedNode → Nat
  | .loadOp _ _ => 5
  | .letOp ⟨code, _⟩ =>
    match code with
    | .umulw _ | .smulw _ => 4
    | .mul _ => 3
    | .fshl _ | .fshr _ => 2
    | _ => 1

/-- True for memory loads and address-offset additions (`add ptr, imm`). -/
def SchedNode.isLoadOrAddrImm : SchedNode → Bool
  | .loadOp _ _ => true
  | .letOp ⟨code, args⟩ =>
    match code, args with
    | .add (.bits 64), (_, .imm _, ()) => true
    | .add (.bits 64), (.imm _, _, ()) => true
    | _, _ => false

/-- True iff `SchedNode` is a wide multiply (`umulw`/`smulw`) that benefits from executing inside
a live 1-or-2 carry-flag web (`.mulxFast` selection in `SpillFlags`). -/
def SchedNode.isWideMul : SchedNode → Bool
  | .letOp ⟨code, _⟩ =>
    match code with
    | .umulw _ | .smulw _ => true
    | _ => false
  | .loadOp _ _ => false

def collectTailArgLvls (totD extra : Nat) {t : Ty} : Arg K t → List Nat
  | .var idx =>
    if idx < extra then []
    else
      let rel := idx - extra
      if rel < totD then [totD - 1 - rel] else []
  | .imm _ => []

def collectTailArgsLvls (totD extra : Nat) :
    {ts : List Ty} → Tup (Arg K) ts → List Nat
  | [], () => []
  | _ :: _, (a, as) => collectTailArgLvls totD extra a ++ collectTailArgsLvls totD extra as

mutual
/-- Collect all canonical window levels `< totD` referenced anywhere in continuation `tail`. -/
def collectTailLvls {rs : List Ty} (totD extra : Nat) : TFlat rs → List Nat
  | .let_ (ts := ts) op k =>
    collectTailArgsLvls totD extra op.args ++ collectTailLvls totD (extra + ts.length) k
  | .roAddr _ k => collectTailLvls totD (extra + 1) k
  | .fnAddr _ k => collectTailLvls totD (extra + 1) k
  | .load _ a k =>
    collectTailArgLvls totD extra a ++ collectTailLvls totD (extra + 1) k
  | .store v a k =>
    collectTailArgLvls totD extra v ++ collectTailArgLvls totD extra a ++
      collectTailLvls totD extra k
  | .call _ bs args k _ =>
    collectTailArgsLvls totD extra args ++ collectTailLvls totD (extra + bs.length) k
  | .callTable _ bs idx args k =>
    collectTailArgLvls totD extra idx ++ collectTailArgsLvls totD extra args ++
      collectTailLvls totD (extra + bs.length) k
  | .callInd fn bs args k =>
    collectTailArgLvls totD extra fn ++ collectTailArgsLvls totD extra args ++
      collectTailLvls totD (extra + bs.length) k
  | .stackalloc _ _ ts body k =>
    collectTailLvls totD (extra + 1) body ++ collectTailLvls totD (extra + ts.length) k
  | .jnz c t e =>
    collectTailArgLvls totD extra c ++ collectTailLvls totD extra t ++
      collectTailLvls totD extra e
  | .jump _ args => collectTailArgsLvls totD extra args
  | .ret vs => collectTailArgsLvls totD extra vs
  | .exit _ args => collectTailArgsLvls totD extra args
  | .hlt => []
  | .group bodies k =>
    collectTailLvlsB totD extra bodies ++ collectTailLvls totD extra k

/-- Block-list companion of `collectTailLvls`. -/
def collectTailLvlsB {rs : List Ty} (totD extra : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → List Nat
  | _, .nil => []
  | _, .cons (ts := ts) b bs =>
    collectTailLvls totD (extra + ts.length) b ++ collectTailLvlsB totD extra bs
end

/-- Structurally extract up to `fuel` consecutive permutable (`isTotalDet` `.let_` or `.load`)
statements starting at variable depth `curD`. -/
def extractMaxWindow {rs : List Ty} :
    Nat → Nat → TFlat rs → List LvlNode × Nat × TFlat rs
  | 0, curD, tf => ([], curD, tf)
  | fuel + 1, curD, .let_ (ts := ts) op k =>
    if OpCode.isTotalDet op.code then
      match argsToLvl curD op.args with
      | some argsL =>
        let (rest, totD, tail) := extractMaxWindow fuel (curD + ts.length) k
        (⟨curD, .letOp ⟨op.code, argsL⟩⟩ :: rest, totD, tail)
      | none => ([], curD, .let_ op k)
    else ([], curD, .let_ op k)
  | fuel + 1, curD, .load t a k =>
    match argToLvl curD a with
    | some aL =>
      let (rest, totD, tail) := extractMaxWindow fuel (curD + 1) k
      (⟨curD, .loadOp t aL⟩ :: rest, totD, tail)
    | none => ([], curD, .load t a k)
  | _ + 1, curD, tf => ([], curD, tf)

/-- Advance past `skip` straight-line statements, returning `(dAfterSkip, subTFlat)` if valid. -/
def dropSkipPrefix {rs : List Ty} : Nat → Nat → TFlat rs → Option (Nat × TFlat rs)
  | 0, curD, tf => some (curD, tf)
  | s + 1, curD, .let_ (ts := ts) _ k => dropSkipPrefix s (curD + ts.length) k
  | s + 1, curD, .load _ _ k => dropSkipPrefix s (curD + 1) k
  | s + 1, curD, .store _ _ k => dropSkipPrefix s curD k
  | _ + 1, _, _ => none

/-- Precomputed data-dependency DAG and liveness metadata for a straight-line SSA window. -/
structure SchedDag where
  skip : Nat
  d0 : Nat
  totD : Nat
  nodes : Array LvlNode
  preds : Array (Array Nat)
  succs : Array (Array Nat)
  gprDefs : Array (Array Nat)
  flagDefs : Array (Array Nat)
  gprUses : Array (Array Nat)
  flagUses : Array (Array Nat)
  isGprLvl : Array Bool
  tailUses : Array Nat
  opLatency : Array Nat
  isLoadOrAddr : Array Bool
  critHeight : Array Nat
  deriving Inhabited

private def pushUnique (xs : Array Nat) (x : Nat) : Array Nat :=
  if xs.contains x then xs else xs.push x

/-- Build `SchedDag` for up to `maxNodes` statements starting after `skip` in `f : TFlatFn`. -/
def SchedDag.ofTFlatFn (f : TFlatFn) (skip : Nat := 0) (maxNodes : Nat := 512) :
    Option SchedDag := Id.run do
  let some (d0, subTf) := dropSkipPrefix skip f.as.length f.body
    | return none
  let (nodesL, totD, tail) := extractMaxWindow maxNodes d0 subTf
  let nodes := nodesL.toArray
  let k := nodes.size
  if k == 0 then return none
  let mut isGprLvl : Array Bool := Array.replicate totD true
  let mut owner : Trie Nat := .empty
  let mut gprDefs : Array (Array Nat) := Array.replicate k #[]
  let mut flagDefs : Array (Array Nat) := Array.replicate k #[]
  for idx in [0:f.as.length] do
    match listGet? f.as idx with
    | some .bool => isGprLvl := isGprLvl.set! idx false
    | _ => pure ()
  for i in [0:k] do
    let nd := nodes[i]!
    let outs := nd.node.outs
    let mut gds : Array Nat := #[]
    let mut fds : Array Nat := #[]
    for s in [0:outs.length] do
      let lvl := nd.origBase + s
      owner := owner.insert lvl i
      match listGet? outs s with
      | some .bool =>
        if lvl < totD then isGprLvl := isGprLvl.set! lvl false
        fds := fds.push lvl
      | _ =>
        gds := gds.push lvl
    gprDefs := gprDefs.set! i gds
    flagDefs := flagDefs.set! i fds
  let mut preds : Array (Array Nat) := Array.replicate k #[]
  let mut succs : Array (Array Nat) := Array.replicate k #[]
  let mut gprUses : Array (Array Nat) := Array.replicate k #[]
  let mut flagUses : Array (Array Nat) := Array.replicate k #[]
  let mut opLatency : Array Nat := Array.replicate k 1
  let mut isLoadOrAddr : Array Bool := Array.replicate k false
  for i in [0:k] do
    let nd := nodes[i]!
    opLatency := opLatency.set! i nd.node.estLatency
    isLoadOrAddr := isLoadOrAddr.set! i nd.node.isLoadOrAddrImm
    let mut ps : Array Nat := #[]
    let mut gus : Array Nat := #[]
    let mut fus : Array Nat := #[]
    for (ty, lvl) in nd.node.usedTypedLvls do
      match ty with
      | .bool => fus := pushUnique fus lvl
      | _ => gus := pushUnique gus lvl
      if lvl >= d0 then
        match owner.find? lvl with
        | some p => ps := pushUnique ps p
        | none => pure ()
    preds := preds.set! i ps
    gprUses := gprUses.set! i gus
    flagUses := flagUses.set! i fus
    for p in ps do
      succs := succs.set! p (pushUnique succs[p]! i)
  let rawTail := collectTailLvls totD 0 tail
  let mut tailUses : Array Nat := #[]
  for lvl in rawTail do
    if lvl < totD then tailUses := pushUnique tailUses lvl
  let mut critHeight : Array Nat := Array.replicate k 1
  for revIdx in [0:k] do
    let i := k - 1 - revIdx
    let mut maxSucc := 0
    for s in succs[i]! do
      if critHeight[s]! > maxSucc then maxSucc := critHeight[s]!
    critHeight := critHeight.set! i (opLatency[i]! + maxSucc)
  return some {
    skip, d0, totD, nodes, preds, succs, gprDefs, flagDefs,
    gprUses, flagUses, isGprLvl, tailUses, opLatency, isLoadOrAddr, critHeight
  }

/-! ## 3. Seed Topological Schedulers (Lazy-Load Min-Pressure & Critical-Path) -/

/-- Identity topological permutation `[0, 1, ..., k - 1]`. -/
def identityPerm (k : Nat) : Array Nat :=
  (List.range k).toArray

/-- Greedy topological scheduler minimizing live GPR + carry-flag pressure while deferring
memory loads and single-use address offsets until an arithmetic consumer is ready. -/
def greedyMinPressurePerm (dag : SchedDag) : Array Nat := Id.run do
  let k := dag.nodes.size
  let mut remPreds : Array Nat := Array.replicate k 0
  for i in [0:k] do
    remPreds := remPreds.set! i dag.preds[i]!.size
  let mut remUses : Array Nat := Array.replicate dag.totD 0
  for i in [0:k] do
    for l in dag.gprUses[i]! do
      if l < dag.totD then remUses := remUses.set! l (remUses[l]! + 1)
    for l in dag.flagUses[i]! do
      if l < dag.totD then remUses := remUses.set! l (remUses[l]! + 1)
  for l in dag.tailUses do
    if l < dag.totD then remUses := remUses.set! l (remUses[l]! + 1)
  let mut scheduled : Array Bool := Array.replicate k false
  let mut out : Array Nat := Array.mkEmpty k
  let mut lastIssued : Option Nat := none
  for _ in [0:k] do
    let mut bestIdx : Option Nat := none
    let mut bestPriority : Int := -1000000000
    for i in [0:k] do
      if !scheduled[i]! && remPreds[i]! == 0 then
        let mut killedGpr : Int := 0
        for l in dag.gprUses[i]! do
          if l < dag.totD && remUses[l]! == 1 then killedGpr := killedGpr + 1
        let mut killedFlag : Int := 0
        for l in dag.flagUses[i]! do
          if l < dag.totD && remUses[l]! == 1 then killedFlag := killedFlag + 1
        let birthedGpr : Int := Int.ofNat dag.gprDefs[i]!.size
        let birthedFlag : Int := Int.ofNat dag.flagDefs[i]!.size
        let deltaScore : Int :=
          (killedGpr * 14 + killedFlag * 22) - (birthedGpr * 10 + birthedFlag * 12)
        -- Defer loads / immediate-offset address adds until a downstream non-multiply accumulator
        -- consumer is nearly ready (2-hop lookahead across `load -> umulw -> addc`), preventing
        -- upfront hoisting of later-row limb loads that exhaust GPRs.
        let mut consumerUrgency : Int := 0
        if dag.isLoadOrAddr[i]! then
          let mut minHopWait : Nat := 99
          for s in dag.succs[i]! do
            let w1 := if remPreds[s]! > 0 then remPreds[s]! - 1 else 0
            if dag.nodes[s]!.node.isWideMul && !dag.succs[s]!.isEmpty then
              for g in dag.succs[s]! do
                let w2 := w1 + (if remPreds[g]! > 0 then remPreds[g]! - 1 else 0)
                if w2 < minHopWait then minHopWait := w2
            else if w1 < minHopWait then
              minHopWait := w1
          if minHopWait == 0 then consumerUrgency := 12
          else if minHopWait == 1 then consumerUrgency := -8
          else consumerUrgency := -36
        else if dag.nodes[i]!.node.isWideMul && !dag.succs[i]!.isEmpty then
          -- Defer wide multiplies whose accumulator consumer still waits on prior-row carries
          let mut minAccWait : Nat := 99
          for g in dag.succs[i]! do
            let wg := if remPreds[g]! > 0 then remPreds[g]! - 1 else 0
            if wg < minAccWait then minAccWait := wg
          if minAccWait == 0 then consumerUrgency := 10
          else if minAccWait >= 2 then consumerUrgency := -22
        let chainBonus : Int :=
          match lastIssued with
          | some prev => if dag.preds[i]!.contains prev then 9 else 0
          | none => 0
        let heightBonus : Int := Int.ofNat (dag.critHeight[i]! / 2)
        let prio := deltaScore * 10 + consumerUrgency * 10 + chainBonus * 10 + heightBonus
        if prio > bestPriority then
          bestPriority := prio
          bestIdx := some i
    let chosen := bestIdx.getD 0
    scheduled := scheduled.set! chosen true
    out := out.push chosen
    lastIssued := some chosen
    for l in dag.gprUses[chosen]! do
      if l < dag.totD && remUses[l]! > 0 then remUses := remUses.set! l (remUses[l]! - 1)
    for l in dag.flagUses[chosen]! do
      if l < dag.totD && remUses[l]! > 0 then remUses := remUses.set! l (remUses[l]! - 1)
    for s in dag.succs[chosen]! do
      if remPreds[s]! > 0 then remPreds := remPreds.set! s (remPreds[s]! - 1)
  return out

/-- Critical-path latency-first list scheduler with live-pressure tie-breaking. -/
def critPathListPerm (dag : SchedDag) : Array Nat := Id.run do
  let k := dag.nodes.size
  let mut remPreds : Array Nat := Array.replicate k 0
  for i in [0:k] do
    remPreds := remPreds.set! i dag.preds[i]!.size
  let mut scheduled : Array Bool := Array.replicate k false
  let mut out : Array Nat := Array.mkEmpty k
  for _ in [0:k] do
    let mut bestIdx : Option Nat := none
    let mut bestScore : Int := -1000000000
    for i in [0:k] do
      if !scheduled[i]! && remPreds[i]! == 0 then
        let loadPen : Int := if dag.isLoadOrAddr[i]! then -12 else 0
        let sc : Int :=
          Int.ofNat dag.critHeight[i]! * 15 + loadPen - Int.ofNat dag.gprDefs[i]!.size * 4
        if sc > bestScore then
          bestScore := sc
          bestIdx := some i
    let chosen := bestIdx.getD 0
    scheduled := scheduled.set! chosen true
    out := out.push chosen
    for s in dag.succs[chosen]! do
      if remPreds[s]! > 0 then remPreds := remPreds.set! s (remPreds[s]! - 1)
  return out

/-! ## 4. CryptOpt-Style Valid Topological Mutations -/

/-- Inverse position table `posOf[node] = position_in_perm`. -/
def invertPerm (perm : Array Nat) : Array Nat := Id.run do
  let k := perm.size
  let mut posOf : Array Nat := Array.replicate k 0
  for pos in [0:k] do
    let nd := perm[pos]!
    if nd < k then posOf := posOf.set! nd pos
  return posOf

/-- Exact valid topological window `[lo, hi]` for moving node `v` within `perm`. -/
def validDepWindow (dag : SchedDag) (posOf : Array Nat) (v : Nat) : Nat × Nat := Id.run do
  let k := dag.nodes.size
  let mut lo := 0
  for p in dag.preds[v]! do
    if posOf[p]! + 1 > lo then lo := posOf[p]! + 1
  let mut hi := k - 1
  for s in dag.succs[v]! do
    if posOf[s]! > 0 then
      if posOf[s]! - 1 < hi then hi := posOf[s]! - 1
    else
      hi := 0
  return (lo, hi)

/-- Relocate element at `srcPos` to `dstPos`, shifting intervening elements. -/
def moveElem (perm : Array Nat) (srcPos dstPos : Nat) : Array Nat := Id.run do
  if srcPos == dstPos || srcPos >= perm.size || dstPos >= perm.size then
    return perm
  let v := perm[srcPos]!
  let mut cand := perm
  if dstPos < srcPos then
    for j in [0 : srcPos - dstPos] do
      let idx := srcPos - j
      cand := cand.set! idx cand[idx - 1]!
    cand := cand.set! dstPos v
  else
    for j in [srcPos : dstPos] do
      cand := cand.set! j cand[j + 1]!
    cand := cand.set! dstPos v
  return cand

/-- CryptOpt dependency-window single-node move (`50%` local radius, `50%` full window). -/
def mutateWindowMove (dag : SchedDag) (perm : Array Nat) (rng : RlsRng) :
    Array Nat × RlsRng := Id.run do
  let k := perm.size
  if k <= 1 then return (perm, rng)
  let mut r := rng
  let posOf := invertPerm perm
  for _ in [0:6] do
    let (vPos, r1) := r.nextNat k
    let (mode, r2) := r1.nextNat 2
    r := r2
    let v := perm[vPos]!
    let (lo, hi) := validDepWindow dag posOf v
    if lo < hi then
      let (lo', hi') :=
        if mode == 0 then
          let l := if vPos > 6 then Nat.max lo (vPos - 6) else lo
          let h := Nat.min hi (vPos + 6)
          if l < h then (l, h) else (lo, hi)
        else (lo, hi)
      let span := hi' - lo'
      let (off, r3) := r.nextNat span
      r := r3
      let rawTgt := lo' + off
      let tgt := if rawTgt >= vPos then rawTgt + 1 else rawTgt
      return (moveElem perm vPos tgt, r)
  return (perm, r)

/-- Independent adjacent topological swap (`perm[i] <-> perm[i + 1]`). -/
def mutateAdjacentSwap (dag : SchedDag) (perm : Array Nat) (rng : RlsRng) :
    Array Nat × RlsRng := Id.run do
  let k := perm.size
  if k <= 1 then return (perm, rng)
  let mut r := rng
  for _ in [0:8] do
    let (pos, r1) := r.nextNat (k - 1)
    r := r1
    let u := perm[pos]!
    let v := perm[pos + 1]!
    if !dag.preds[v]!.contains u then
      let cand := (perm.set! pos v).set! (pos + 1) u
      return (cand, r)
  return (perm, r)

/-- Coupled producer-consumer block-move: moves `v` within its topological window and pulls
any single-consumer predecessor `u` (`succs[u] == #[v]`) immediately before `v` (or pushes a
single-predecessor consumer immediately after `v`). -/
def mutateBlockMove (dag : SchedDag) (perm : Array Nat) (rng : RlsRng) :
    Array Nat × RlsRng := Id.run do
  let (cand0, r1) := mutateWindowMove dag perm rng
  let (dir, r2) := r1.nextNat 2
  let k := cand0.size
  if k <= 2 then return (cand0, r2)
  let (pickPos, r3) := r2.nextNat k
  let v := cand0[pickPos]!
  let mut cand := cand0
  if dir == 0 then
    -- Pull single-use predecessor u right to vPos - 1
    if dag.preds[v]!.size >= 1 then
      for u in dag.preds[v]! do
        if dag.succs[u]!.size == 1 then
          let posOf := invertPerm cand
          let uPos := posOf[u]!
          let vPos := posOf[v]!
          let (uLo, _) := validDepWindow dag posOf u
          if vPos > 0 && uPos < vPos - 1 && uLo <= vPos - 1 then
            cand := moveElem cand uPos (vPos - 1)
  else
    -- Push single-pred consumer w right to vPos + 1
    if dag.succs[v]!.size == 1 then
      let w := dag.succs[v]![0]!
      let posOf := invertPerm cand
      let vPos := posOf[v]!
      let wPos := posOf[w]!
      let (wLo, wHi) := validDepWindow dag posOf w
      if vPos + 1 < wPos && wLo <= vPos + 1 && vPos + 1 <= wHi then
        cand := moveElem cand wPos (vPos + 1)
  return (cand, r3)

/-- Combined CryptOpt topological mutator dispatching across window moves, coupled block-moves,
adjacent swaps, and 2-step burst mutations. -/
def mutateTopological (dag : SchedDag) (perm : Array Nat) (rng : RlsRng) :
    Array Nat × RlsRng :=
  let (kind, r1) := rng.nextNat 10
  if kind < 4 then
    mutateWindowMove dag perm r1
  else if kind < 7 then
    mutateBlockMove dag perm r1
  else if kind < 9 then
    mutateAdjacentSwap dag perm r1
  else
    let (p1, r2) := mutateBlockMove dag perm r1
    mutateAdjacentSwap dag p1 r2

/-! ## 5. Multi-Tier Cost Evaluators (Static Pressure/Latency, Backend Spills, MCA, `rdtscp`) -/

/-- Tier-1 `O(k)` static cost breakdown for fast surrogate RLS exploration. -/
structure StaticCost where
  peakGprs : Nat
  excessGprSq : Nat
  liveRangeSum : Nat
  flagOver2 : Nat
  makespan : Nat
  score : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate Tier-1 static live-GPR pressure, carry-flag web contention, and 4-wide superscalar
latency scoreboard makespan in `O(k)`. -/
def evalStaticCost (dag : SchedDag) (perm : Array Nat) (availGprs : Nat := 13) :
    StaticCost := Id.run do
  let k := perm.size
  let totD := dag.totD
  -- Last-use position (`k` = live into tail; `0` = unused)
  let mut lastUse : Array Nat := Array.replicate totD 0
  let mut isUsed : Array Bool := Array.replicate totD false
  for pos in [0:k] do
    let nd := perm[pos]!
    for l in dag.gprUses[nd]! do
      if l < totD then
        lastUse := lastUse.set! l pos
        isUsed := isUsed.set! l true
    for l in dag.flagUses[nd]! do
      if l < totD then
        lastUse := lastUse.set! l pos
        isUsed := isUsed.set! l true
  for l in dag.tailUses do
    if l < totD then
      lastUse := lastUse.set! l k
      isUsed := isUsed.set! l true
  let mut liveGpr : Nat := 0
  let mut liveFlag : Nat := 0
  for l in [0:dag.d0] do
    if isUsed[l]! then
      if dag.isGprLvl[l]! then liveGpr := liveGpr + 1 else liveFlag := liveFlag + 1
  let mut peakGprs := liveGpr
  let mut excessGprSq := 0
  let mut liveRangeSum := 0
  let mut flagOver2 := 0
  let mut mulOutsideWeb := 0
  -- Scoreboard ready cycle per level
  let mut readyCycle : Array Nat := Array.replicate totD 0
  let mut makespan := 0
  for pos in [0:k] do
    let nd := perm[pos]!
    if dag.nodes[nd]!.node.isWideMul && liveFlag == 0 then
      mulOutsideWeb := mulOutsideWeb + 1
    let minIssueSlot := pos / 4
    let mut opReady := minIssueSlot
    for l in dag.gprUses[nd]! do
      if l < totD && readyCycle[l]! > opReady then opReady := readyCycle[l]!
    for l in dag.flagUses[nd]! do
      if l < totD && readyCycle[l]! > opReady then opReady := readyCycle[l]!
    let doneCycle := opReady + dag.opLatency[nd]!
    if doneCycle > makespan then makespan := doneCycle
    for l in dag.gprDefs[nd]! do
      if l < totD then
        readyCycle := readyCycle.set! l doneCycle
        if isUsed[l]! then liveGpr := liveGpr + 1
    for l in dag.flagDefs[nd]! do
      if l < totD then
        readyCycle := readyCycle.set! l doneCycle
        if isUsed[l]! then liveFlag := liveFlag + 1
    if liveGpr > peakGprs then peakGprs := liveGpr
    if liveGpr > availGprs then
      let ex := liveGpr - availGprs
      excessGprSq := excessGprSq + ex * ex
    liveRangeSum := liveRangeSum + liveGpr
    if liveFlag > 2 then
      flagOver2 := flagOver2 + (liveFlag - 2)
    -- Kill operands whose last use is `pos`
    for l in dag.gprUses[nd]! do
      if l < totD && lastUse[l]! == pos then
        if liveGpr > 0 then liveGpr := liveGpr - 1
    for l in dag.flagUses[nd]! do
      if l < totD && lastUse[l]! == pos then
        if liveFlag > 0 then liveFlag := liveFlag - 1
  let peakEx := if peakGprs > availGprs then peakGprs - availGprs else 0
  let score :=
    peakEx * 40000 + excessGprSq * 2500 + flagOver2 * 6000 +
      mulOutsideWeb * 900 + makespan * 350 + liveRangeSum * 8
  return { peakGprs, excessGprSq, liveRangeSum, flagOver2, makespan, score }

private def trieValues {α : Type} : Trie α → List α
  | .empty => []
  | .node v e o =>
    let hd := match v with | some x => [x] | none => []
    hd ++ trieValues e ++ trieValues o

/-- Count `(spillLoads, spillStores)` in `Hints.pre`. -/
def countHintSpillMoves {R V C : Type} (h : Hints R V C) : Nat × Nat :=
  (trieValues h.pre).foldl (fun (ld, st) ps =>
    ps.moves.foldl (fun (ld, st) mv =>
      match mv with
      | .ld _ _ | .vld _ _ _ => (ld + 1, st)
      | .st _ _ | .vst _ _ _ => (ld, st + 1)
      | _ => (ld, st)) (ld, st)) (0, 0)

/-- Tier-2 exact target-backend codegen metrics for a scheduled `TFlatFn`. -/
structure BackendMetrics where
  nslots : Nat
  spillLoads : Nat
  spillStores : Nat
  totalSpills : Nat
  savedRegs : Nat
  numDirectives : Nat
  textBytes : Nat
  makespan : Nat
  score : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate Tier-2 target backend cost (`earlyOptFlat` -> `midStageFlat` -> `spillHintsFn` ->
`compileFlatFn`), parameterized by any `I : Isa`, `lt : LegalTarget`, and optional `.text` byte
measurer `measureBytes?`. -/
def evalBackendCost (I : Isa) (lt : LegalTarget) (dag : SchedDag) (srcFn : TFlatFn)
    (perm : Array Nat) (measureBytes? : List I.Directive → Option Nat := fun _ => none)
    (availGprs : Nat := 13) :
    Option (BackendMetrics × I.Hints × List I.Directive) := do
  let sh : SchedPerm := { skip := dag.skip, perm := perm.toList }
  if !checkSchedPermFn sh srcFn then none
  else
    let fn' := applySchedPermFn sh srcFn
    let ef := earlyOptFlat fn'
    let mf := midStageFlat lt ef
    let h := spillHintsFn I mf.toFn
    let (lds, sts) := countHintSpillMoves h
    match compileFlatFn I lt h fn' with
    | .error _ => none
    | .ok dirs =>
      let byts := (measureBytes? dirs).getD (dirs.length * 4)
      let st := evalStaticCost dag perm availGprs
      let totSp := lds + sts
      let score :=
        totSp * 4500 + h.nslots * 1800 + h.saved.length * 250 +
          dirs.length * 260 + byts * 15 + st.makespan * 120
      let m : BackendMetrics := {
        nslots := h.nslots
        spillLoads := lds
        spillStores := sts
        totalSpills := totSp
        savedRegs := h.saved.length
        numDirectives := dirs.length
        textBytes := byts
        makespan := st.makespan
        score := score
      }
      some (m, h, dirs)

/-! ## 6. Two-Stage Bet-and-Run CryptOpt RLS Engine -/

/-- Configuration for the two-stage CryptOpt RLS schedule optimizer. -/
structure RlsConfig where
  seed : UInt64 := 0xFC5A2026
  skip : Nat := 0
  maxWindowNodes : Nat := 512
  availGprs : Nat := 13
  /-- Number of independent bet-and-run seed trajectories in Phase 1. -/
  numSeeds : Nat := 4
  /-- Fast Tier-1 static RLS iterations per seed trajectory. -/
  staticItersPerSeed : Nat := 800
  /-- Tier-2 exact backend compiler-in-the-loop RLS refinement iterations. -/
  backendRefineIters : Nat := 80
  deriving DecidableEq, Repr, Inhabited

/-- Result of `runRlsSearch`, carrying the kernel-verified `[H1]` `SchedPerm`, BEFORE vs AFTER
metrics, total RLS iterations evaluated, and emitted directives/hints. -/
structure RlsResult (I : Isa) where
  schedPerm : SchedPerm
  verified : Bool
  windowNodes : Nat
  totalStaticIters : Nat
  totalBackendIters : Nat
  beforeStatic : StaticCost
  afterStatic : StaticCost
  beforeBackend : BackendMetrics
  afterBackend : BackendMetrics
  bestHints : I.Hints
  beforeDirs : List I.Directive
  afterDirs : List I.Directive

/-- Run two-stage CryptOpt Random Local Search on `srcFn : TFlatFn`:
- **Phase 1 (Bet-and-Run Static RLS):** Runs `cfg.numSeeds` trajectories (starting from identity,
  `greedyMinPressurePerm`, `critPathListPerm`, and randomized topological walks) for
  `cfg.staticItersPerSeed` topological mutations each (`<=`-acceptance walk as in CryptOpt).
- **Phase 2 (Backend Compiler-in-the-Loop RLS):** Evaluates all Phase-1 winners with the real
  backend (`Spill.hints` + `compileFlatFn`), then runs `cfg.backendRefineIters` exact compiler
  mutations from the best candidate, returning a `checkSchedPermFn`-verified `SchedPerm`. -/
def runRlsSearch (I : Isa) (lt : LegalTarget) (srcFn : TFlatFn) (cfg : RlsConfig := {})
    (measureBytes? : List I.Directive → Option Nat := fun _ => none) :
    Except String (RlsResult I) := Id.run do
  let some dag := SchedDag.ofTFlatFn srcFn cfg.skip cfg.maxWindowNodes
    | return .error s!"{srcFn.name}: no permutable straight-line SSA window at skip={cfg.skip}"
  let k := dag.nodes.size
  let idPerm := identityPerm k
  let beforeSt := evalStaticCost dag idPerm cfg.availGprs
  let some (beforeBk, beforeHints, beforeDirs) :=
      evalBackendCost I lt dag srcFn idPerm measureBytes? cfg.availGprs
    | return .error s!"{srcFn.name}: baseline backend compilation failed"

  -- Build seed pool: identity, greedy min-pressure, critical-path, plus perturbed seeds
  let greedyPerm := greedyMinPressurePerm dag
  let critPerm := critPathListPerm dag
  let baseSeeds : Array (Array Nat) := #[idPerm, greedyPerm, critPerm]

  let mut rng : RlsRng := ⟨cfg.seed⟩
  let mut candidates : Array (Array Nat) := #[idPerm, greedyPerm, critPerm]
  let mut totalStatic : Nat := 0

  let nTraj := Nat.max 1 cfg.numSeeds
  for tIdx in [0:nTraj] do
    let startPerm :=
      if tIdx < baseSeeds.size then baseSeeds[tIdx]!
      else greedyPerm
    let mut cur := startPerm
    let mut curSc := (evalStaticCost dag cur cfg.availGprs).score
    let mut trajBest := cur
    let mut trajBestSc := curSc
    for _ in [0:cfg.staticItersPerSeed] do
      let (cand, rng') := mutateTopological dag cur rng
      rng := rng'
      totalStatic := totalStatic + 1
      let sc := (evalStaticCost dag cand cfg.availGprs).score
      if sc <= curSc then
        cur := cand
        curSc := sc
        if sc < trajBestSc then
          trajBest := cand
          trajBestSc := sc
    candidates := candidates.push trajBest

  -- Phase 2: Evaluate seed pool + Phase-1 winners on exact compiler backend
  let mut bestPerm := idPerm
  let mut bestBk := beforeBk
  let mut bestHints := beforeHints
  let mut bestDirs := beforeDirs
  let mut totalBackend : Nat := 1

  for cand in candidates do
    totalBackend := totalBackend + 1
    match evalBackendCost I lt dag srcFn cand measureBytes? cfg.availGprs with
    | some (bk, h, dirs) =>
      if bk.score < bestBk.score then
        bestPerm := cand
        bestBk := bk
        bestHints := h
        bestDirs := dirs
    | none => pure ()

  -- Exact compiler-in-the-loop CryptOpt RLS walk (`<=` acceptance directly on backend score)
  let mut walkPerm := bestPerm
  let mut walkScore := bestBk.score
  for _ in [0:cfg.backendRefineIters] do
    let (propPerm, rng') := mutateTopological dag walkPerm rng
    rng := rng'
    totalBackend := totalBackend + 1
    match evalBackendCost I lt dag srcFn propPerm measureBytes? cfg.availGprs with
    | some (bk, h, dirs) =>
      if bk.score <= walkScore then
        walkPerm := propPerm
        walkScore := bk.score
        if bk.score < bestBk.score then
          bestPerm := propPerm
          bestBk := bk
          bestHints := h
          bestDirs := dirs
    | none => pure ()

  let finalSh : SchedPerm := { skip := cfg.skip, perm := bestPerm.toList }
  let isOk := checkSchedPermFn finalSh srcFn
  let afterSt := evalStaticCost dag bestPerm cfg.availGprs
  return .ok {
    schedPerm := finalSh
    verified := isOk
    windowNodes := k
    totalStaticIters := totalStatic
    totalBackendIters := totalBackend
    beforeStatic := beforeSt
    afterStatic := afterSt
    beforeBackend := beforeBk
    afterBackend := bestBk
    bestHints := bestHints
    beforeDirs := beforeDirs
    afterDirs := bestDirs
  }

/-- Render a verified `[H1]` `SchedPerm` certificate as a pure Lean definition literal. -/
def renderSchedPermHintLean (defName : String) (sh : SchedPerm) : String :=
  let permStr := String.intercalate ", " (sh.perm.map toString)
  s!"def {defName} : SchedPerm := \{\n  skip := {sh.skip}\n  perm := [{permStr}]\n}"

/-! ## 7. `llvm-mca` & Live Hardware `rdtscp` Evaluators -/

/-- Parsed `llvm-mca` microarchitectural metrics (`rThroughputX100` = `Block RThroughput * 100`). -/
structure McaMetrics where
  iterations : Nat
  instructions : Nat
  totalCycles : Nat
  cyclesPerIterX100 : Nat
  totalUOps : Nat
  rThroughputX100 : Nat
  deriving DecidableEq, Repr, Inhabited

private def parseNatDigits (s : String) : Option Nat :=
  let t := s.trimAscii.toString
  if t.isEmpty then none else t.toNat?

private def parseDecimalX100 (s : String) : Option Nat :=
  let t := s.trimAscii.toString
  match t.splitOn "." with
  | [whole] => do
    let w ← whole.toNat?
    some (w * 100)
  | [whole, frac] => do
    let w ← whole.toNat?
    let fPad := (frac ++ "00").take 2
    let f ← fPad.toString.toNat?
    some (w * 100 + f)
  | _ => none

/-- Parse `llvm-mca` summary text into `McaMetrics`. -/
def parseLlvmMcaOutput (out : String) : Option McaMetrics := Id.run do
  let mut iters : Option Nat := none
  let mut insns : Option Nat := none
  let mut cycs : Option Nat := none
  let mut uops : Option Nat := none
  let mut rthr : Option Nat := none
  for line in out.splitOn "\n" do
    let trimmed := line.trimAscii.toString
    if trimmed.startsWith "Iterations:" then
      iters := parseNatDigits ((trimmed.drop 11).toString)
    else if trimmed.startsWith "Instructions:" then
      insns := parseNatDigits ((trimmed.drop 13).toString)
    else if trimmed.startsWith "Total Cycles:" then
      cycs := parseNatDigits ((trimmed.drop 13).toString)
    else if trimmed.startsWith "Total uOps:" then
      uops := parseNatDigits ((trimmed.drop 11).toString)
    else if trimmed.startsWith "Block RThroughput:" then
      rthr := parseDecimalX100 ((trimmed.drop 18).toString)
  match iters, insns, cycs, uops with
  | some it, some ins, some cy, some uo =>
    let itSafe := if it == 0 then 1 else it
    let cpi := (cy * 100) / itSafe
    some {
      iterations := it
      instructions := ins / itSafe
      totalCycles := cy
      cyclesPerIterX100 := cpi
      totalUOps := uo / itSafe
      rThroughputX100 := rthr.getD 0
    }
  | _, _, _, _ => none

/-- Discover an available `llvm-mca` binary on the host (`PATH` or standard LLVM install paths). -/
def findLlvmMcaBin? : IO (Option String) := do
  let candidates := [
    "llvm-mca",
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/llvm-mca",
    "/usr/bin/llvm-mca",
    "/usr/local/bin/llvm-mca"
  ]
  for bin in candidates do
    try
      let res ← IO.Process.output { cmd := bin, args := #["--version"] }
      if res.exitCode == 0 then return some bin
    catch _ =>
      pure ()
  return none

/-- Run `llvm-mca` on an AT&T or Intel assembly snippet `asmText` using a temporary scratch file
outside the worktree. -/
def evalLlvmMca (asmText : String) (mcpu : String := "znver3") (iterations : Nat := 100)
    (mcaBin? : Option String := none) : IO (Option McaMetrics) := do
  let some bin ← (match mcaBin? with | some b => pure (some b) | none => findLlvmMcaBin?)
    | return none
  let rnd ← IO.rand 0 1000000000
  let t ← IO.monoNanosNow
  let tmpAsm : System.FilePath := s!"/tmp/leanqbe_fc5a_mca_{rnd}_{t}.s"
  try
    IO.FS.writeFile tmpAsm asmText
    let res ← IO.Process.output {
      cmd := bin
      args := #[s!"-mcpu={mcpu}", s!"-iterations={iterations}", tmpAsm.toString]
    }
    try IO.FS.removeFile tmpAsm catch _ => pure ()
    if res.exitCode != 0 then return none
    return parseLlvmMcaOutput res.stdout
  catch _ =>
    try IO.FS.removeFile tmpAsm catch _ => pure ()
    return none

/-- Live hardware `rdtscp` A/B benchmark result (cycles scaled ×100 for `0.01`-cycle precision). -/
structure RdtscpBenchResult where
  parityPassed : Bool
  numBatches : Nat
  batchSize : Nat
  beforeMedianCyclesX100 : Nat
  afterMedianCyclesX100 : Nat
  beforeMinCyclesX100 : Nat
  afterMinCyclesX100 : Nat
  deriving DecidableEq, Repr, Inhabited

private def mkRdtscpHarnessC (symBefore symAfter : String) (inLimbs outLimbs : Nat)
    (limbMaskHex : String) (numBatches batchSize : Nat) : String :=
  String.intercalate "\n" [
    "#include <stdint.h>",
    "#include <stdio.h>",
    "#include <stdlib.h>",
    "#include <string.h>",
    "#include <x86intrin.h>",
    "",
    s!"extern void {symBefore}(uint64_t *out, const uint64_t *a, const uint64_t *b);",
    s!"extern void {symAfter}(uint64_t *out, const uint64_t *a, const uint64_t *b);",
    "",
    "static uint64_t splitmix64(uint64_t *s) {",
    "  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);",
    "  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;",
    "  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;",
    "  return z ^ (z >> 31);",
    "}",
    "",
    "static inline uint64_t ticks_start(void) {",
    "  _mm_lfence();",
    "  uint64_t t = __rdtsc();",
    "  _mm_lfence();",
    "  return t;",
    "}",
    "",
    "static inline uint64_t ticks_end(void) {",
    "  unsigned int aux;",
    "  uint64_t t = __rdtscp(&aux);",
    "  _mm_lfence();",
    "  return t;",
    "}",
    "",
    "static int cmp_u64(const void *x, const void *y) {",
    "  uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y;",
    "  return (a > b) - (a < b);",
    "}",
    "",
    "int main(void) {",
    s!"  const int IN_L = {inLimbs}, OUT_L = {outLimbs};",
    s!"  const uint64_t MASK = {limbMaskHex}ULL;",
    s!"  const int NB = {numBatches}, BS = {batchSize};",
    "  uint64_t a[16], b[16], outA[16], outB[16];",
    "  uint64_t rng = 0xC25519FC5AULL;",
    "  /* 1. Exact limb-by-limb parity check across 64 random vectors */",
    "  for (int v = 0; v < 64; v++) {",
    "    for (int i = 0; i < IN_L; i++) {",
    "      a[i] = splitmix64(&rng) & MASK;",
    "      b[i] = splitmix64(&rng) & MASK;",
    "    }",
    "    memset(outA, 0, sizeof(outA));",
    "    memset(outB, 0, sizeof(outB));",
    s!"    {symBefore}(outA, a, b);",
    s!"    {symAfter}(outB, a, b);",
    "    for (int i = 0; i < OUT_L; i++) {",
    "      if (outA[i] != outB[i]) {",
    "        printf(\"PARITY_FAIL\\n\");",
    "        return 2;",
    "      }",
    "    }",
    "  }",
    "  /* 2. Warmup */",
    "  for (int w = 0; w < 4000; w++) {",
    s!"    {symBefore}(outA, a, b);",
    s!"    {symAfter}(outB, a, b);",
    "  }",
    "  /* 3. CryptOpt Appendix-A randomly interleaved serialized rdtscp batches */",
    "  uint64_t samplesA[128], samplesB[128];",
    "  int limB = NB < 128 ? NB : 128;",
    "  for (int batch = 0; batch < limB; batch++) {",
    "    int order = (int)(splitmix64(&rng) & 1ULL);",
    "    for (int step = 0; step < 2; step++) {",
    "      int which = (step == 0) ? order : (1 - order);",
    "      if (which == 0) {",
    "        uint64_t t0 = ticks_start();",
    "        for (int it = 0; it < BS; it++) {",
    "          /* Serialized latency-chained dependency via zero-masked pointer XOR */",
    "          uintptr_t z = (uintptr_t)(outA[0] & 0ULL);",
    "          const uint64_t *pa = (const uint64_t *)((uintptr_t)a ^ z);",
    "          __asm__ volatile(\"\" : \"+r\"(pa) : \"m\"(outA[0]));",
    s!"          {symBefore}(outA, pa, b);",
    "          __asm__ volatile(\"\" : : \"m\"(outA[0]) : \"memory\");",
    "        }",
    "        uint64_t t1 = ticks_end();",
    "        samplesA[batch] = ((t1 - t0) * 100ULL) / (uint64_t)BS;",
    "      } else {",
    "        uint64_t t0 = ticks_start();",
    "        for (int it = 0; it < BS; it++) {",
    "          uintptr_t z = (uintptr_t)(outB[0] & 0ULL);",
    "          const uint64_t *pa = (const uint64_t *)((uintptr_t)a ^ z);",
    "          __asm__ volatile(\"\" : \"+r\"(pa) : \"m\"(outB[0]));",
    s!"          {symAfter}(outB, pa, b);",
    "          __asm__ volatile(\"\" : : \"m\"(outB[0]) : \"memory\");",
    "        }",
    "        uint64_t t1 = ticks_end();",
    "        samplesB[batch] = ((t1 - t0) * 100ULL) / (uint64_t)BS;",
    "      }",
    "    }",
    "  }",
    "  qsort(samplesA, (size_t)limB, sizeof(uint64_t), cmp_u64);",
    "  qsort(samplesB, (size_t)limB, sizeof(uint64_t), cmp_u64);",
    "  printf(\"RDTSCP_OK %llu %llu %llu %llu\\n\",",
    "         (unsigned long long)samplesA[limB / 2],",
    "         (unsigned long long)samplesB[limB / 2],",
    "         (unsigned long long)samplesA[0],",
    "         (unsigned long long)samplesB[0]);",
    "  return 0;",
    "}",
    ""
  ]

/-- Discover an available C compiler (`gcc` or `clang`) for live `rdtscp` benchmarking.
Prefers `/usr/bin/gcc` so `lake env` internal clang header paths never miss `<stddef.h>`. -/
def findCCBin? : IO (Option String) := do
  for cc in ["/usr/bin/gcc", "gcc", "clang"] do
    try
      let res ← IO.Process.output { cmd := cc, args := #["--version"] }
      if res.exitCode == 0 then return some cc
    catch _ => pure ()
  return none

/-- Stage-3 `llvm-mca`-in-the-loop CryptOpt RLS refinement: mutates `initRes.schedPerm` for
`mcaIters` steps, accepting valid schedules that improve `(mca.cyclesPerIterX100 * 20 +
bk.totalSpills * 250 + bk.textBytes)` on the target CPU pipeline model (`mcpu`). -/
def refineWithLlvmMca (I : Isa) (lt : LegalTarget) (srcFn : TFlatFn) (initRes : RlsResult I)
    (renderAsm : List I.Directive → String)
    (measureBytes? : List I.Directive → Option Nat := fun _ => none)
    (mcaIters : Nat := 30) (mcpu : String := "znver3") (seed : UInt64 := 0xFC5ACA26) :
    IO (RlsResult I) := do
  let some dag := SchedDag.ofTFlatFn srcFn initRes.schedPerm.skip 512
    | return initRes
  let some mcaBin ← findLlvmMcaBin?
    | return initRes
  let some mca0 ← evalLlvmMca (renderAsm initRes.afterDirs) mcpu 100 (some mcaBin)
    | return initRes
  let mcaObjective (mca : McaMetrics) (bk : BackendMetrics) : Nat :=
    mca.cyclesPerIterX100 * 25 + mca.rThroughputX100 * 8 + bk.totalSpills * 300 + bk.textBytes
  let mut bestPerm := initRes.schedPerm.perm.toArray
  let mut bestBk := initRes.afterBackend
  let mut bestHints := initRes.bestHints
  let mut bestDirs := initRes.afterDirs
  let mut bestObj := mcaObjective mca0 bestBk
  let mut walkPerm := bestPerm
  let mut walkObj := bestObj
  let mut rng : RlsRng := ⟨seed⟩
  let mut extraBk : Nat := 0
  for _ in [0:mcaIters] do
    let (cand, rng') := mutateTopological dag walkPerm rng
    rng := rng'
    extraBk := extraBk + 1
    match evalBackendCost I lt dag srcFn cand measureBytes? 13 with
    | none => pure ()
    | some (bk, h, dirs) =>
      -- Fast prune: only invoke llvm-mca when spills/directives are competitive
      if bk.totalSpills <= bestBk.totalSpills + 4 &&
          bk.numDirectives <= bestBk.numDirectives + 10 then
        match ← evalLlvmMca (renderAsm dirs) mcpu 100 (some mcaBin) with
        | none => pure ()
        | some mca =>
          let obj := mcaObjective mca bk
          if obj <= walkObj then
            walkPerm := cand
            walkObj := obj
            if obj < bestObj then
              bestObj := obj
              bestPerm := cand
              bestBk := bk
              bestHints := h
              bestDirs := dirs
  let finalSh : SchedPerm := { skip := initRes.schedPerm.skip, perm := bestPerm.toList }
  return {
    initRes with
    schedPerm := finalSh
    verified := checkSchedPermFn finalSh srcFn
    totalBackendIters := initRes.totalBackendIters + extraBk
    afterStatic := evalStaticCost dag bestPerm 13
    afterBackend := bestBk
    bestHints := bestHints
    afterDirs := bestDirs
  }

/-- Run CryptOpt-style 31-batch randomly interleaved live `rdtscp` hardware cycle benchmark
comparing `asmBefore` (`symBefore`) vs `asmAfter` (`symAfter`), with 64-vector output parity
verification before measurement. All temporary files live in `/tmp` and are cleaned up on exit. -/
def benchmarkPairRdtscp (symBefore asmBefore symAfter asmAfter : String)
    (inLimbs : Nat := 4) (outLimbs : Nat := 8)
    (limbMaskHex : String := "0xFFFFFFFFFFFFFFFF")
    (numBatches : Nat := 31) (batchSize : Nat := 400) :
    IO (Except String RdtscpBenchResult) := do
  let some cc ← findCCBin?
    | return .error "no C compiler (clang/gcc) found for live rdtscp benchmark"
  let rnd ← IO.rand 0 1000000000
  let t ← IO.monoNanosNow
  let pfx := s!"/tmp/leanqbe_fc5a_rdtscp_{rnd}_{t}"
  let fBefore : System.FilePath := s!"{pfx}_before.s"
  let fAfter : System.FilePath := s!"{pfx}_after.s"
  let fMain : System.FilePath := s!"{pfx}_main.c"
  let fExe : System.FilePath := s!"{pfx}_bench"
  let cleanup : IO Unit := do
    for p in [fBefore, fAfter, fMain, fExe] do
      try IO.FS.removeFile p catch _ => pure ()
  try
    IO.FS.writeFile fBefore asmBefore
    IO.FS.writeFile fAfter asmAfter
    IO.FS.writeFile fMain
      (mkRdtscpHarnessC symBefore symAfter inLimbs outLimbs limbMaskHex numBatches batchSize)
    let comp ← IO.Process.output {
      cmd := cc
      args := #["-O3", "-march=native", fMain.toString, fBefore.toString, fAfter.toString,
                "-o", fExe.toString]
    }
    if comp.exitCode != 0 then
      cleanup
      return .error s!"rdtscp harness compile failed: {comp.stderr}"
    let run ← IO.Process.output { cmd := fExe.toString, args := #[] }
    cleanup
    if run.exitCode == 2 then
      return .error "PARITY_FAIL between BEFORE and AFTER schedules"
    if run.exitCode != 0 then
      return .error s!"rdtscp harness execution failed: {run.stderr}"
    let line := (run.stdout.splitOn "\n").headD "" |>.trimAscii.toString
    match line.splitOn " " with
    | ["RDTSCP_OK", medA, medB, minA, minB] =>
      match medA.toNat?, medB.toNat?, minA.toNat?, minB.toNat? with
      | some ma, some mb, some na, some nb =>
        return .ok {
          parityPassed := true
          numBatches := numBatches
          batchSize := batchSize
          beforeMedianCyclesX100 := ma
          afterMedianCyclesX100 := mb
          beforeMinCyclesX100 := na
          afterMinCyclesX100 := nb
        }
      | _, _, _, _ => return .error s!"unexpected rdtscp output numbers: {line}"
    | _ => return .error s!"unexpected rdtscp output: {line}"
  catch e =>
    cleanup
    return .error s!"rdtscp exception: {e}"

end

end LeanQbe.T.Examples.FiatCrypto.CryptOpt
