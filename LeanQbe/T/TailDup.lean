module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.Fold

/-!
# Tail Duplication of Small Join/Trampoline Blocks (`LeanQbe.T.TailDup`)

Two-phase `O(N)` verified typed-IR tail-duplication pass (`Func.tailDup`, `G2-P3.1c`):

1. **Phase 1 (`TailDup.buildPlan`, untrusted `O(N)` `TFlat` planner)**:
   Scans `reifyFunc f` bottom-up tracking exact incoming jump counts (`JumpMap`) and straight-line
   instruction lengths (`tailInstrs?`), identifying unreachable blocks (`.drop`) and tiny join/tail
   blocks (`.dup`: `≤ maxInstrs` instructions terminating in `.jump` / `.ret` / `.exit` / `.hlt`
   with `1 .. maxPreds` predecessors, non-self-recursive, and acyclic with respect to other `.dup`
   blocks in the same `.group`).
2. **Phase 2 (`TailDup.validatePlan` + `TailDup.rewriteExpr`, verified PHOAS pass)**:
   Single `O(N)` validator at `(UnitV, BoolL)` checking structural alignment, ensuring `.dup`
   blocks never target `.dup`/`.drop` blocks and reachable `.keep`/`k` code never targets `.drop`
   blocks, followed by a single-pass PHOAS rewriter (`DupL V L rs`) that duplicates `.dup` blocks
   directly into their callers and unwraps `.group`s whose blocks are all duplicated/dropped.
3. **`Func.tailDup` / `Fn.tailDup`**:
   Runs bounded fixpoint iterations (`cfg.maxIters`, stopping early when `!plan.hasChanges`),
   handling chains of tiny trampolines and nested `.group` unwrapping cleanly.

Correctness (`LeanQbe/T/TailDupLemmas.lean`): `Func.tailDup_wf`, `Func.tailDup_spec`,
`tailDup_wp`, `Func.tailDup_callsOk`, `Fn.tailDup_wf`, `Fn.tailDup_spec`, `Fn.tailDup_callsOk`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

namespace TailDup

/-! ## Configuration and Structural Plan (`TailDupConfig`, `DupAct`, `DupPlan`) -/

/-- Configuration knobs for tiny join-block tail duplication (`Func.tailDup`). -/
structure TailDupConfig where
  /-- Maximum non-terminator instructions in a duplicated block. -/
  maxInstrs : Nat := 2
  /-- Maximum incoming jump count (`1 .. maxPreds`) for a duplicated block. -/
  maxPreds : Nat := 2
  /-- Allow duplicating tiny blocks terminating in `.ret`. -/
  allowRet : Bool := true
  /-- Allow duplicating tiny blocks terminating in `.exit` or `.hlt`. -/
  allowExit : Bool := true
  /-- Allow `.load` / `.store` among the instructions of a duplicated block. -/
  allowMem : Bool := true
  /-- Allow `.call` among the instructions of a duplicated block. -/
  allowCall : Bool := false
  /-- Drop unreachable blocks (`0` incoming jumps). -/
  dropDead : Bool := true
  /-- Maximum tail-duplication iterations (`tailDupOnce`). -/
  maxIters : Nat := 3
  /-- Allow duplicating tiny `.jnz` loop-latch blocks whose arms both `.jump`. -/
  allowJnzLatch : Bool := true
  /-- Maximum non-terminator instructions in an eligible `.jnz` latch block. -/
  maxLatchInstrs : Nat := 2
  /-- Maximum incoming jump count (`1 .. maxLatchPreds`) for an eligible `.jnz` latch block. -/
  maxLatchPreds : Nat := 8
  /-- Require `.jnz` latch candidates to target an enclosing self-loop header block. -/
  requireLoopHdr : Bool := true
  /-- Specialize multi-caller / self-recursive join blocks on constant parameters
  that resolve a `.jnz`. -/
  constSpec : Bool := true
  /-- Maximum constant-arg join specialization iterations (`constSpecOnce`). -/
  constSpecIters : Nat := 2
  deriving Repr, DecidableEq

/-- Default tail-duplication configuration (`≤ 2` instrs, `≤ 2` preds, `.jmp`/`.ret`). -/
def defaultConfig : TailDupConfig := {}

/-- Per-block action inside a `.group` node. -/
inductive DupAct : Type
  | keep
  | dup
  | drop
  deriving DecidableEq, Repr

mutual
/-- Structural tail-duplication plan tree mirroring an `Expr` / `TFlat`. -/
inductive DupPlan : Type
  | leaf
  | node1 (k : DupPlan)
  | node2 (t e : DupPlan)
  | group (acts : List DupAct) (bs : DupPlanB) (k : DupPlan)
  deriving DecidableEq, Repr

/-- Block-list companion of `DupPlan`. -/
inductive DupPlanB : Type
  | nil
  | cons (b : DupPlan) (bs : DupPlanB)
  deriving DecidableEq, Repr
end

mutual
/-- True iff `plan` drops or duplicates at least one block. -/
def DupPlan.hasChanges : DupPlan → Bool
  | .leaf => false
  | .node1 k => k.hasChanges
  | .node2 t e => t.hasChanges || e.hasChanges
  | .group acts bs k =>
    acts.any (fun | .keep => false | _ => true) || bs.hasChanges || k.hasChanges

/-- Block-list companion of `DupPlan.hasChanges`. -/
def DupPlanB.hasChanges : DupPlanB → Bool
  | .nil => false
  | .cons b bs => b.hasChanges || bs.hasChanges
end

/-! ## Phase 1: Untrusted `O(N)` Bottom-Up `TFlat` Planner -/

/-- Label-level jump-count map with small-to-large merge via `Trie Nat`. -/
structure JumpMap where
  trie : Trie Nat
  keys : List Nat
  card : Nat

def JumpMap.empty : JumpMap := ⟨.empty, [], 0⟩

def JumpMap.singleton (lvl : Nat) : JumpMap :=
  ⟨Trie.empty.insert lvl 1, [lvl], 1⟩

def JumpMap.get (m : JumpMap) (lvl : Nat) : Nat :=
  m.trie.getD lvl 0

def JumpMap.add (m : JumpMap) (lvl cnt : Nat) : JumpMap :=
  if cnt == 0 then m
  else match m.trie.find? lvl with
  | none => ⟨m.trie.insert lvl cnt, lvl :: m.keys, m.card + 1⟩
  | some cur => ⟨m.trie.insert lvl (cur + cnt), m.keys, m.card⟩

/-- Erase all label levels in `[lo, lo + len)` from `m`. -/
def JumpMap.eraseRange (m : JumpMap) (lo len : Nat) : JumpMap :=
  if m.card == 0 || len == 0 then m
  else
    let rec go (t : Trie Nat) (cur : Nat) : Nat → Trie Nat
      | 0 => t
      | rem + 1 =>
        let t' := if (t.find? cur).isSome then t.erase cur else t
        go t' (cur + 1) rem
    let keys' := m.keys.filter fun k => !(lo ≤ k && k < lo + len)
    if keys'.isEmpty then .empty
    else ⟨go m.trie lo len, keys', keys'.length⟩

/-- Small-to-large additive merge of two `JumpMap`s. -/
def JumpMap.merge (a b : JumpMap) : JumpMap :=
  if a.card == 0 then b
  else if b.card == 0 then a
  else
    let (small, big) := if a.card ≤ b.card then (a, b) else (b, a)
    small.keys.foldl (fun acc k =>
      match small.trie.find? k with
      | some c => acc.add k c
      | none => acc) big

/-- Add `factor` copies of `src` into `dst`. -/
def JumpMap.addScaled (dst src : JumpMap) (factor : Nat) : JumpMap :=
  if factor == 0 || src.card == 0 then dst
  else if factor == 1 && dst.card == 0 then src
  else src.keys.foldl (fun acc k =>
    match src.trie.find? k with
    | some c => acc.add k (c * factor)
    | none => acc) dst

/-- Collect local label levels in `[lo, lo + len)` with nonzero jump count in `m`. -/
def collectLocal (lo len : Nat) (m : JumpMap) : List Nat :=
  let rec go (cur : Nat) : Nat → List Nat → List Nat
    | 0, acc => acc
    | rem + 1, acc =>
      let acc' := if m.get cur > 0 then cur :: acc else acc
      go (cur + 1) rem acc'
  go lo len []

/-- Post-simplification bottom-up summary of a `TFlat` subtree. -/
structure PlanInfo where
  jumps : JumpMap
  tailInstrs? : Option Nat
  changed : Bool

/-- Build `(blockId, localSuccs)` adjacency list from precomputed block summaries. -/
def buildAdj (lo len : Nat) : Nat → List PlanInfo → List (Nat × List Nat)
  | _, [] => []
  | id, bi :: rest => (id, collectLocal lo len bi.jumps) :: buildAdj lo len (id + 1) rest

/-- Accumulate jump counts from all reachable blocks plus entry `ik`. -/
def mergeReachJumps (nl : Nat) (dropDead : Bool) (reach : List Nat) :
    Nat → List PlanInfo → JumpMap → JumpMap
  | _, [], acc => acc
  | idx, bi :: rest, acc =>
    let isReach := !dropDead || reach.contains (nl + idx)
    let acc' := if isReach then acc.merge bi.jumps else acc
    mergeReachJumps nl dropDead reach (idx + 1) rest acc'

/-- Check if block `bi` at `lvl` is an eligible tiny non-self-recursive tail-dup candidate. -/
def isDupCandidate (cfg : TailDupConfig) (lvl : Nat) (totalJumps : JumpMap)
    (bi : PlanInfo) : Bool :=
  let preds := totalJumps.get lvl
  1 ≤ preds && preds ≤ cfg.maxPreds &&
    bi.jumps.get lvl == 0 &&
    match bi.tailInstrs? with
    | some n => n ≤ cfg.maxInstrs
    | none => false

/-- True when a `.jnz` arm is a single trivial terminator allowed by `cfg`. -/
def trivJnzTermOk (cfg : TailDupConfig) {rs : List Ty} : TFlat rs → Bool
  | .jump _ _ => true
  | .ret _ => cfg.allowRet
  | .exit _ _ | .hlt => cfg.allowExit
  | _ => false

/-- Inspect whether `b` is a straight-line prefix followed by `.jnz _ t e` whose arms are both
trivial terminators allowed by `cfg`, returning `(instrCount, hasMem)`. -/
def trivJnzInfo? (cfg : TailDupConfig) {rs : List Ty} : TFlat rs → Nat → Bool →
    Option (Nat × Bool)
  | .let_ _ k, n, m => trivJnzInfo? cfg k (n + 1) m
  | .load _ _ k, n, _ | .store _ _ k, n, _ => trivJnzInfo? cfg k (n + 1) true
  | .jnz _ t e, n, m =>
    if trivJnzTermOk cfg t && trivJnzTermOk cfg e then some (n, m) else none
  | _, _, _ => none

/-- Check whether block `bi` at `lvl` in `[nl, nl + len)` qualifies as a tiny `.jnz`
loop-latch candidate under `cfg` (targeting an enclosing loop header `< nl`, or a sibling
back-edge header `s < lvl` when the latch exits directly via `.ret`/`.exit`/`.hlt` with no
second `.jump`). -/
def isJnzLatchCandidate (cfg : TailDupConfig) (nl len : Nat) (adj : List (Nat × List Nat))
    (entryJumps : JumpMap) (lvl : Nat) (totalJumps : JumpMap) (loopHdrs : List Nat)
    (bi : PlanInfo) (cand : Option (Nat × Bool)) : Bool :=
  if !cfg.allowJnzLatch then false
  else
    match cand with
    | none => false
    | some (ins, hasM) =>
      let preds := totalJumps.get lvl
      if !(ins ≤ cfg.maxLatchInstrs && 1 ≤ preds && preds ≤ cfg.maxLatchPreds &&
          (cfg.allowMem || !hasM) && bi.jumps.get lvl == 0) then false
      else if !cfg.requireLoopHdr then true
      else
        let outerSuccs := collectLocal 0 nl bi.jumps
        if outerSuccs.any (fun s => loopHdrs.contains s) then true
        else if entryJumps.get lvl > 0 then false
        else
          let localSuccs := collectLocal nl len bi.jumps
          -- Only duplicate a same-group back-edge `.jnz` latch when its ONLY jump target
          -- is the back-edge header (i.e. exit arm is `.ret`/`.exit`/`.hlt`, strictly
          -- eliminating unconditional `jmp`s without multiplying cold-exit `jmp`s).
          bi.jumps.card == 1 && localSuccs.any fun s =>
            s < lvl && (reachFixpoint forwardReachStep adj (len + 1) [s]).contains lvl

/-- Variant of `chooseActs` allowing cycle breaking when `defer` would stall a
2-block mutual cycle: only defer to `t > lvl` when `t` does not jump back to `lvl`. -/
def hasAcyclicHigherEligible (cfg : TailDupConfig) (nl len lvl : Nat)
    (adj : List (Nat × List Nat)) (entryJumps totalJumps : JumpMap) (loopHdrs : List Nat)
    (reach : List Nat) (bis : List PlanInfo) (latchCands : List (Option (Nat × Bool)))
    (localSuccs : List Nat) : Bool :=
  let rec checkIdx (idx : Nat) : List PlanInfo → List (Option (Nat × Bool)) → Bool
    | [], _ => false
    | b :: bs, lcs =>
      let t := nl + idx
      let lc := lcs.headD none
      let elig := isDupCandidate cfg t totalJumps b ||
        isJnzLatchCandidate cfg nl len adj entryJumps t totalJumps loopHdrs b lc
      if t > lvl && localSuccs.contains t && (!cfg.dropDead || reach.contains t) &&
          elig && b.jumps.get lvl == 0 then true
      else checkIdx (idx + 1) bs (lcs.drop 1)
  checkIdx 0 bis latchCands

/-- Select `DupAct` for each block in a `.group`, guaranteeing no `.dup` block targets `.dup` or
`.drop` in the same `.group` (including optional tiny `.jnz` loop-latch candidates). -/
def chooseActs (cfg : TailDupConfig) (nl len : Nat) (adj : List (Nat × List Nat))
    (entryJumps : JumpMap) (reach : List Nat) (totalJumps : JumpMap) (loopHdrs : List Nat)
    (allBis : List PlanInfo) (allLcs : List (Option (Nat × Bool))) :
    Nat → List PlanInfo → List (Option (Nat × Bool)) → List Nat → List Nat → List DupAct
  | _, [], _, _, _ => []
  | idx, bi :: rest, lcRest, dupSet, dupTargets =>
    let lvl := nl + idx
    if cfg.dropDead && !reach.contains lvl then
      .drop :: chooseActs cfg nl len adj entryJumps reach totalJumps loopHdrs allBis allLcs
        (idx + 1) rest (lcRest.drop 1) dupSet dupTargets
    else
      let localSuccs := collectLocal nl len bi.jumps
      let cand := isDupCandidate cfg lvl totalJumps bi ||
        isJnzLatchCandidate cfg nl len adj entryJumps lvl totalJumps loopHdrs bi
          (lcRest.headD none)
      let conflict := dupTargets.contains lvl || localSuccs.any (fun t => dupSet.contains t)
      let defer := hasAcyclicHigherEligible cfg nl len lvl adj entryJumps totalJumps loopHdrs
        reach allBis allLcs localSuccs
      if cand && !conflict && !defer then
        .dup :: chooseActs cfg nl len adj entryJumps reach totalJumps loopHdrs allBis allLcs
          (idx + 1) rest (lcRest.drop 1) (lvl :: dupSet) (localSuccs ++ dupTargets)
      else
        .keep :: chooseActs cfg nl len adj entryJumps reach totalJumps loopHdrs allBis allLcs
          (idx + 1) rest (lcRest.drop 1) dupSet dupTargets

/-- Merge outer jumps and `changed` flag across `acts` and `bis`, scaling `.dup` blocks' outer
jumps by their incoming predecessor count `totalJumps.get (nl + idx)`. -/
def mergeGroupInfo (nl len : Nat) (totalJumps : JumpMap) :
    Nat → List DupAct → List PlanInfo → JumpMap → Bool → JumpMap × Bool
  | _, [], _, jAcc, cAcc => (jAcc, cAcc)
  | _, _, [], jAcc, cAcc => (jAcc, cAcc)
  | idx, .keep :: acts, bi :: bis, jAcc, cAcc =>
    mergeGroupInfo nl len totalJumps (idx + 1) acts bis
      (jAcc.merge (bi.jumps.eraseRange nl len)) (cAcc || bi.changed)
  | idx, .dup :: acts, bi :: bis, jAcc, _ =>
    let preds := totalJumps.get (nl + idx)
    mergeGroupInfo nl len totalJumps (idx + 1) acts bis
      (jAcc.addScaled (bi.jumps.eraseRange nl len) preds) true
  | idx, .drop :: acts, _ :: bis, jAcc, _ =>
    mergeGroupInfo nl len totalJumps (idx + 1) acts bis jAcc true

/-- Decide the `.group` plan and post-duplication `PlanInfo`. -/
def decideGroup (cfg : TailDupConfig) (nl : Nat) (loopHdrs : List Nat)
    (sig : List (List Ty)) (pbs : DupPlanB) (bis : List PlanInfo)
    (latchCands : List (Option (Nat × Bool))) (pk : DupPlan) (ik : PlanInfo) :
    DupPlan × PlanInfo :=
  let len := sig.length
  if len == 0 then
    (.group [] pbs pk, ⟨ik.jumps, ik.tailInstrs?, true⟩)
  else
    let init := collectLocal nl len ik.jumps
    let adj := buildAdj nl len nl bis
    let reach :=
      if cfg.dropDead then reachFixpoint forwardReachStep adj (len + 1) init else []
    let totalJumps := mergeReachJumps nl cfg.dropDead reach 0 bis ik.jumps
    let acts := chooseActs cfg nl len adj ik.jumps reach totalJumps loopHdrs bis latchCands 0 bis
      latchCands [] []
    let (jumps, changed) :=
      mergeGroupInfo nl len totalJumps 0 acts bis (ik.jumps.eraseRange nl len) ik.changed
    (.group acts pbs pk, ⟨jumps, none, changed⟩)

/-- Extend `loopHdrs` with any cyclic loop-header block `[nl, nl + bis.length)` from `bis`
(either direct self-loop `bi.jumps.get lvl > 0` or multi-block cycle in `adj`). -/
def collectSelfLoopHdrs (nl : Nat) (loopHdrs : List Nat) (bis : List PlanInfo) : List Nat :=
  let len := bis.length
  let adj := buildAdj nl len nl bis
  let rec go (idx : Nat) (acc : List Nat) : List PlanInfo → List Nat
    | [] => acc
    | bi :: rest =>
      let lvl := nl + idx
      let inCycle := bi.jumps.get lvl > 0 ||
        let succs := collectLocal nl len bi.jumps
        !succs.isEmpty && (reachFixpoint forwardReachStep adj (len + 1) succs).contains lvl
      let acc' := if inCycle then lvl :: acc else acc
      go (idx + 1) acc' rest
  go 0 loopHdrs bis

mutual
/-- Pass-1 planner tracking enclosing self-loop headers `loopHdrs` alongside label depth `nl`. -/
def buildPlanWithHdrs (cfg : TailDupConfig) {rs : List Ty} (loopHdrs : List Nat) (nl : Nat) :
    TFlat rs → DupPlan × PlanInfo
  | .let_ _ k =>
    let (pk, ik) := buildPlanWithHdrs cfg loopHdrs nl k
    (.node1 pk, ⟨ik.jumps, ik.tailInstrs?.map (· + 1), ik.changed⟩)
  | .load _ _ k | .store _ _ k =>
    let (pk, ik) := buildPlanWithHdrs cfg loopHdrs nl k
    let ti := if cfg.allowMem then ik.tailInstrs?.map (· + 1) else none
    (.node1 pk, ⟨ik.jumps, ti, ik.changed⟩)
  | .call _ _ _ k =>
    let (pk, ik) := buildPlanWithHdrs cfg loopHdrs nl k
    let ti := if cfg.allowCall then ik.tailInstrs?.map (· + 1) else none
    (.node1 pk, ⟨ik.jumps, ti, ik.changed⟩)
  | .jnz _ t e =>
    let (pt, it) := buildPlanWithHdrs cfg loopHdrs nl t
    let (pe, ie) := buildPlanWithHdrs cfg loopHdrs nl e
    (.node2 pt pe, ⟨it.jumps.merge ie.jumps, none, it.changed || ie.changed⟩)
  | .jump j _ =>
    if j < nl then
      (.leaf, ⟨JumpMap.singleton (nl - 1 - j), some 0, false⟩)
    else
      (.leaf, ⟨.empty, some 0, false⟩)
  | .ret _ =>
    (.leaf, ⟨.empty, if cfg.allowRet then some 0 else none, false⟩)
  | .exit _ _ | .hlt =>
    (.leaf, ⟨.empty, if cfg.allowExit then some 0 else none, false⟩)
  | .group (sig := sig) bodies k =>
    let nl' := nl + sig.length
    let innerHdrs :=
      if cfg.allowJnzLatch then
        let (_, rawBis, _) :=
          buildPlanWithHdrsB { cfg with allowJnzLatch := false } loopHdrs nl' bodies
        collectSelfLoopHdrs nl loopHdrs rawBis
      else loopHdrs
    let (pbs, bis, latchCands) := buildPlanWithHdrsB cfg innerHdrs nl' bodies
    let (pk, ik) := buildPlanWithHdrs cfg innerHdrs nl' k
    decideGroup cfg nl loopHdrs sig pbs bis latchCands pk ik

/-- Block-list companion of `buildPlanWithHdrs`. -/
def buildPlanWithHdrsB (cfg : TailDupConfig) {rs : List Ty} (loopHdrs : List Nat) (nl : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → DupPlanB × List PlanInfo × List (Option (Nat × Bool))
  | _, .nil => (.nil, [], [])
  | _, .cons b bs =>
    let (pb, ib) := buildPlanWithHdrs cfg loopHdrs nl b
    let (pbs, bis, lcs) := buildPlanWithHdrsB cfg loopHdrs nl bs
    let lc := if cfg.allowJnzLatch then trivJnzInfo? cfg b 0 false else none
    (.cons pb pbs, ib :: bis, lc :: lcs)
end

/-- Single-pass bottom-up planner over `TFlat rs` tracking enclosing label depth `nl`. -/
def buildPlan (cfg : TailDupConfig) {rs : List Ty} (nl : Nat) (tf : TFlat rs) :
    DupPlan × PlanInfo :=
  buildPlanWithHdrs cfg [] nl tf

/-! ## Phase 2: Verified `O(N)` Plan Validator & Single-Pass PHOAS Rewriter -/

/-- Unit variable representation used by `validatePlan`. -/
abbrev UnitV : Ty → Type := fun _ => Unit

/-- Boolean label-liveness representation used by `validatePlan` (`true` = live, `false` = dead). -/
abbrev BoolL : List Ty → Type := fun _ => Bool

/-- Single-pass PHOAS label representation for `rewriteExpr`. -/
inductive DupL (V : Ty → Type) (L : List Ty → Type) (rs : List Ty) : List Ty → Type
  | keep {ts : List Ty} (l : L ts) : DupL V L rs ts
  | dead {ts : List Ty} : DupL V L rs ts
  | dup {ts : List Ty} (body : Tup (Arg V) ts → Expr V L rs) : DupL V L rs ts

/-- Filter a group signature `sig` keeping only blocks with `DupAct.keep`. -/
def filterActsSig (acts : List DupAct) (sig : List (List Ty)) : List (List Ty) :=
  match sig with
  | [] => []
  | ts :: sig' =>
    match acts with
    | .keep :: acts' => ts :: filterActsSig acts' sig'
    | .dup :: acts' | .drop :: acts' => filterActsSig acts' sig'
    | [] => []
termination_by structural sig

/-- Tuple of `false` (dead) boolean labels matching `sig`. -/
def allFalse : (sig : List (List Ty)) → Tup BoolL sig
  | [] => ()
  | _ :: sig => (false, allFalse sig)

/-- Label-liveness tuple for validating `.dup` blocks (`true` iff `.keep`). -/
def noDupBoolTup : List DupAct → (sig : List (List Ty)) → Tup BoolL sig
  | _, [] => ()
  | [], _ :: sig => (false, allFalse sig)
  | .keep :: acts, _ :: sig => (true, noDupBoolTup acts sig)
  | .dup :: acts, _ :: sig | .drop :: acts, _ :: sig => (false, noDupBoolTup acts sig)

/-- Label-liveness tuple for validating `.keep` blocks and entry `k` (`true` iff `.keep` or
`.dup`). -/
def dupBoolTup : List DupAct → (sig : List (List Ty)) → Tup BoolL sig
  | _, [] => ()
  | [], _ :: sig => (false, allFalse sig)
  | .keep :: acts, _ :: sig | .dup :: acts, _ :: sig => (true, dupBoolTup acts sig)
  | .drop :: acts, _ :: sig => (false, dupBoolTup acts sig)

/-- Tuple of `.dead` labels matching `sig`. -/
def deadTup {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (sig : List (List Ty)) → Tup (DupL V L rs) sig
  | [] => ()
  | _ :: sig => (.dead, deadTup sig)

/-- Expand kept output labels `Tup L (filterActsSig acts sig)` into `Tup (DupL V L rs) sig`
(marking `.dup` and `.drop` slots as `.dead`). -/
def expandKeepLabels {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (acts : List DupAct) → (sig : List (List Ty)) → Tup L (filterActsSig acts sig) →
    Tup (DupL V L rs) sig
  | _, [], () => ()
  | [], _ :: sig, () => (.dead, deadTup sig)
  | .keep :: acts, _ :: sig, (j, js) => (.keep j, expandKeepLabels acts sig js)
  | .dup :: acts, _ :: sig, js | .drop :: acts, _ :: sig, js =>
    (.dead, expandKeepLabels acts sig js)

mutual
/-- Single-pass `O(N)` validator checking plan structure and verifying no reachable `.jump`
targets a dropped (`.dead`) label. -/
def validatePlan {rs : List Ty} (plan : DupPlan) : Expr UnitV BoolL rs → Bool
  | .let_ (ts := ts) _ k =>
    match plan with | .node1 pk => validatePlan pk (k (Tup.units ts)) | _ => false
  | .load _ _ k =>
    match plan with | .node1 pk => validatePlan pk (k ()) | _ => false
  | .store _ _ k =>
    match plan with | .node1 pk => validatePlan pk k | _ => false
  | .call _ (bs := bs) _ k =>
    match plan with | .node1 pk => validatePlan pk (k (Tup.units bs)) | _ => false
  | .jnz _ t e =>
    match plan with | .node2 pt pe => validatePlan pt t && validatePlan pe e | _ => false
  | .jump ok _ =>
    match plan with | .leaf => ok | _ => false
  | .ret _ | .exit _ _ | .hlt =>
    match plan with | .leaf => true | _ => false
  | .group (sig := sig) bodies k =>
    match plan with
    | .group acts pbs pk =>
      let lsNo := noDupBoolTup acts sig
      let lsYes := dupBoolTup acts sig
      validateDupBlocks acts pbs (bodies lsNo) &&
      validateKeptBlocks acts pbs (bodies lsYes) &&
      validatePlan pk (k lsYes)
    | _ => false

/-- Validate every `.dup` block under `lsNo` (verifying exact `acts`/`pbs`/`sig` lengths). -/
def validateDupBlocks {rs : List Ty} (acts : List DupAct) (pbs : DupPlanB) :
    {sig : List (List Ty)} → Blocks UnitV BoolL rs sig → Bool
  | [], .nil =>
    match acts, pbs with | [], .nil => true | _, _ => false
  | ts :: _, .cons b bs =>
    match acts, pbs with
    | .dup :: acts', .cons pb pbs' =>
      validatePlan pb (b (Tup.units ts)) && validateDupBlocks acts' pbs' bs
    | .keep :: acts', .cons _ pbs' | .drop :: acts', .cons _ pbs' =>
      validateDupBlocks acts' pbs' bs
    | _, _ => false

/-- Validate every `.keep` block under `lsYes`. -/
def validateKeptBlocks {rs : List Ty} (acts : List DupAct) (pbs : DupPlanB) :
    {sig : List (List Ty)} → Blocks UnitV BoolL rs sig → Bool
  | [], .nil =>
    match acts, pbs with | [], .nil => true | _, _ => false
  | ts :: _, .cons b bs =>
    match acts, pbs with
    | .keep :: acts', .cons pb pbs' =>
      validatePlan pb (b (Tup.units ts)) && validateKeptBlocks acts' pbs' bs
    | .dup :: acts', .cons _ pbs' | .drop :: acts', .cons _ pbs' =>
      validateKeptBlocks acts' pbs' bs
    | _, _ => false
end

mutual
/-- Single-pass verified PHOAS rewriter guided by `DupPlan`. -/
def rewriteExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (plan : DupPlan) :
    Expr (Arg V) (DupL V L rs) rs → Expr V L rs
  | .let_ op k =>
    match plan with
    | .node1 pk => .let_ (flattenOp op) fun xs => rewriteExpr pk (k (toArgTup xs))
    | _ => .hlt
  | .load t a k =>
    match plan with
    | .node1 pk => .load t (flattenArg a) fun v => rewriteExpr pk (k (.var v))
    | _ => .hlt
  | .store v a k =>
    match plan with
    | .node1 pk => .store (flattenArg v) (flattenArg a) (rewriteExpr pk k)
    | _ => .hlt
  | .call f args k =>
    match plan with
    | .node1 pk => .call f (flattenArgs args) fun xs => rewriteExpr pk (k (toArgTup xs))
    | _ => .hlt
  | .jnz c t e =>
    match plan with
    | .node2 pt pe => .jnz (flattenArg c) (rewriteExpr pt t) (rewriteExpr pe e)
    | _ => .hlt
  | .jump j args =>
    match plan with
    | .leaf =>
      match j with
      | .keep l => .jump l (flattenArgs args)
      | .dead => .hlt
      | .dup body => body (flattenArgs args)
    | _ => .hlt
  | .ret vs =>
    match plan with | .leaf => .ret (flattenArgs vs) | _ => .hlt
  | .exit f args =>
    match plan with | .leaf => .exit f (flattenArgs args) | _ => .hlt
  | .hlt =>
    match plan with | .leaf => .hlt | _ => .hlt
  | .group (sig := sig) bodies k =>
    match plan with
    | .group acts pbs pk =>
      if acts.any (· == .keep) then
        .group (sig := filterActsSig acts sig)
          (fun Js =>
            let lsNo := expandKeepLabels acts sig Js
            let lsDup := buildDupLabels acts pbs (bodies lsNo) lsNo
            rewriteKeptBlocks acts pbs (bodies lsDup))
          (fun Js =>
            let lsNo := expandKeepLabels acts sig Js
            let lsDup := buildDupLabels acts pbs (bodies lsNo) lsNo
            rewriteExpr pk (k lsDup))
      else
        let lsNo := deadTup sig
        let lsDup := buildDupLabels acts pbs (bodies lsNo) lsNo
        rewriteExpr pk (k lsDup)
    | _ => .hlt

/-- Build `Tup (DupL V L rs) sig` replacing `.dup` positions with `.dup` closures over `lsNo`. -/
def buildDupLabels {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List DupAct) (pbs : DupPlanB) :
    {sig : List (List Ty)} → Blocks (Arg V) (DupL V L rs) rs sig →
    Tup (DupL V L rs) sig → Tup (DupL V L rs) sig
  | [], .nil, () => ()
  | _ :: sig, .cons b bs, (l, ls) =>
    match acts, pbs with
    | .dup :: acts', .cons pb pbs' =>
      (.dup (fun args => rewriteExpr pb (b args)), buildDupLabels acts' pbs' bs ls)
    | .keep :: acts', .cons _ pbs' =>
      (l, buildDupLabels acts' pbs' bs ls)
    | .drop :: acts', .cons _ pbs' =>
      (.dead, buildDupLabels acts' pbs' bs ls)
    | _, _ => (.dead, deadTup sig)

/-- Emit only blocks marked `.keep` in `acts`, building `Blocks V L rs (filterActsSig acts sig)`. -/
def rewriteKeptBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List DupAct) (pbs : DupPlanB) :
    {sig : List (List Ty)} → Blocks (Arg V) (DupL V L rs) rs sig →
    Blocks V L rs (filterActsSig acts sig)
  | [], .nil => .nil
  | _ :: _, .cons b bs =>
    match acts, pbs with
    | .keep :: acts', .cons pb pbs' =>
      .cons (fun xs => rewriteExpr pb (b (toArgTup xs))) (rewriteKeptBlocks acts' pbs' bs)
    | .dup :: acts', .cons _ pbs' | .drop :: acts', .cons _ pbs' =>
      rewriteKeptBlocks acts' pbs' bs
    | .keep :: acts', .nil =>
      .cons (fun _ => .hlt) (rewriteKeptBlocks acts' .nil bs)
    | .dup :: acts', .nil | .drop :: acts', .nil =>
      rewriteKeptBlocks acts' .nil bs
    | [], _ => .nil
end

/-! ## 3. Constant-Argument Join Specialization (`constSpec`) -/

/-- Typed member lookup (`Member ty ts`) from a `Nat` parameter position `p`. -/
@[reducible] def specMember? : Nat → (ty : Ty) → (ts : List Ty) → Option (Member ty ts)
  | 0, ty, t :: _ => if h : t = ty then some (h ▸ .here) else none
  | p + 1, ty, _ :: ts => (specMember? p ty ts).map .there
  | _, _, [] => none

/-- Signature obtained by dropping parameter at `m` from `ts`. -/
@[reducible] def specEraseMem {α : Type} {u : α} : {ts : List α} → Member u ts → List α
  | _ :: ts, .here => ts
  | t :: _, .there m => t :: specEraseMem m

/-- Read element at `m` from `Tup f ts`. -/
def specGetTupMem {f : Ty → Type} {u : Ty} : {ts : List Ty} → Member u ts → Tup f ts → f u
  | _ :: _, .here, (x, _) => x
  | _ :: _, .there m, (_, xs) => specGetTupMem m xs

/-- Drop element at `m` from `Tup f ts`. -/
def specDropTupMem {f : Ty → Type} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → Tup f ts → Tup f (specEraseMem m)
  | _ :: _, .here, (_, xs) => xs
  | _ :: _, .there m, (x, xs) => (x, specDropTupMem m xs)

/-- Insert element `v : f u` at `m` into `Tup f (specEraseMem m)`. -/
def specInsertTupMem {f : Ty → Type} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → f u → Tup f (specEraseMem m) → Tup f ts
  | _ :: _, .here, v, xs => (v, xs)
  | _ :: _, .there m, v, xs => (xs.1, specInsertTupMem m v xs.2)

/-- Per-block specialization action inside a `.group` node. -/
inductive BlockSpecAct : Type
  | keep
  | spec (paramIdx : Nat) (ty : Ty) (vals : List (Val ty)) (keepOrig : Bool)

mutual
/-- Structural plan guiding constant-argument join specialization. -/
inductive SpecPlan : Type
  | leaf
  | node1 (k : SpecPlan)
  | node2 (t e : SpecPlan)
  | group (acts : List BlockSpecAct) (bs : SpecPlanB) (k : SpecPlan)

/-- Block-list companion of `SpecPlan`. -/
inductive SpecPlanB : Type
  | nil
  | cons (b : SpecPlan) (bs : SpecPlanB)
end

mutual
/-- True iff `p` specializes at least one block. -/
def SpecPlan.hasChanges : SpecPlan → Bool
  | .leaf => false
  | .node1 k => k.hasChanges
  | .node2 t e => t.hasChanges || e.hasChanges
  | .group acts bs k =>
    acts.any (fun | .keep => false | _ => true) || bs.hasChanges || k.hasChanges

/-- Block-list companion of `SpecPlan.hasChanges`. -/
def SpecPlanB.hasChanges : SpecPlanB → Bool
  | .nil => false
  | .cons b bs => b.hasChanges || bs.hasChanges
end

/-! ### Phase 1: Untrusted `O(N)` `TFlat` Constant-Arg Join Planner (`buildSpecPlan`) -/

/-- Pure opcodes safe for compile-time constant folding during join specialization. -/
def isSpecFoldOp {sig rs : List Ty} : OpCode sig rs → Bool
  | .copy _ => true
  | .not t => !t.hasFloat
  | .and t | .or t | .xor t => !t.hasFloat
  | .cmp _ t _ _ => !t.hasFloat
  | .select t => !t.hasFloat
  | .add t | .sub t | .mul t | .neg t => !t.hasFloat
  | .shl t | .lshr t | .ashr t | .rotl t | .rotr t => !t.hasFloat
  | .zext m n | .sext m n => Nat.ble m n
  | .trunc m n => Nat.ble n m
  | .ofBool _ => true
  | _ => false

/-- Only `.bool` and `.bits w` parameters are eligible for specialization. -/
def isSpecTy : Ty → Bool
  | .bool => true
  | .bits _ => true
  | _ => false

/-- Optional typed constant value for one `.jump` argument slot. -/
abbrev ArgValOpt := Option ((t : Ty) × Val t)

/-- Per-block incoming `.jump` argument list map indexed by label level `lvl`. -/
abbrev SpecStatTrie := Trie (List (List ArgValOpt))

/-- Extract `List ArgValOpt` from `Tup (Arg K) ts`. -/
def tupToArgOpts : {ts : List Ty} → Tup (Arg K) ts → List ArgValOpt
  | [], () => []
  | t :: _, (.imm v, as) => some ⟨t, v⟩ :: tupToArgOpts as
  | _ :: _, (.var _, as) => none :: tupToArgOpts as

mutual
/-- Collect incoming `.jump` argument summaries across `TFlat` into `SpecStatTrie`. -/
def collectSpecStats {rs : List Ty} (nl : Nat) (acc : SpecStatTrie) :
    TFlat rs → SpecStatTrie
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k => collectSpecStats nl acc k
  | .jnz _ t e => collectSpecStats nl (collectSpecStats nl acc t) e
  | .jump j args =>
    if j < nl then
      let lvl := nl - 1 - j
      acc.insert lvl (tupToArgOpts args :: acc.getD lvl [])
    else acc
  | .ret _ | .exit _ _ | .hlt => acc
  | .group (sig := sig) bs k =>
    let nl' := nl + sig.length
    collectSpecStats nl' (collectSpecStatsB nl' acc bs) k

/-- Block-list companion of `collectSpecStats`. -/
def collectSpecStatsB {rs : List Ty} (nl : Nat) (acc : SpecStatTrie) :
    {s : List (List Ty)} → TBlocks rs s → SpecStatTrie
  | _, .nil => acc
  | _, .cons b bs => collectSpecStatsB nl (collectSpecStats nl acc b) bs
end

mutual
/-- Count self-recursive jumps inside `tf` targeting `selfIdx` (`immCount, totalSelf`). -/
def countSelfImmJumps {rs : List Ty} (selfIdx p : Nat) : TFlat rs → Nat × Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k => countSelfImmJumps selfIdx p k
  | .jnz _ t e =>
    let (a1, b1) := countSelfImmJumps selfIdx p t
    let (a2, b2) := countSelfImmJumps selfIdx p e
    (a1 + a2, b1 + b2)
  | .jump j args =>
    if j == selfIdx then
      match (tupToArgOpts args).drop p |>.headD none with
      | some _ => (1, 1)
      | none => (0, 1)
    else (0, 0)
  | .group (sig := sig) bs k =>
    let (a1, b1) := countSelfImmJumpsB (selfIdx + sig.length) p bs
    let (a2, b2) := countSelfImmJumps (selfIdx + sig.length) p k
    (a1 + a2, b1 + b2)
  | _ => (0, 0)

/-- Block-list companion of `countSelfImmJumps`. -/
def countSelfImmJumpsB {rs : List Ty} (selfIdx p : Nat) :
    {s : List (List Ty)} → TBlocks rs s → Nat × Nat
  | _, .nil => (0, 0)
  | _, .cons b bs =>
    let (a1, b1) := countSelfImmJumps selfIdx p b
    let (a2, b2) := countSelfImmJumpsB selfIdx p bs
    (a1 + a2, b1 + b2)
end

mutual
/-- Exact AST node count of `TFlat rs`. -/
def specFlatSize {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k => 1 + specFlatSize k
  | .jnz _ t e => 1 + specFlatSize t + specFlatSize e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 1
  | .group bs k => 1 + specBlocksSize bs + specFlatSize k

/-- Block-list companion of `specFlatSize`. -/
def specBlocksSize {rs : List Ty} : {s : List (List Ty)} → TBlocks rs s → Nat
  | _, .nil => 0
  | _, .cons b bs => specFlatSize b + specBlocksSize bs
end

mutual
/-- True iff `tf` contains a jump targeting `targetIdx`. -/
def specJumpsTo {rs : List Ty} (targetIdx : Nat) : TFlat rs → Bool
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k => specJumpsTo targetIdx k
  | .jnz _ t e => specJumpsTo targetIdx t || specJumpsTo targetIdx e
  | .jump j _ => j == targetIdx
  | .ret _ | .exit _ _ | .hlt => false
  | .group (sig := sig) bs k =>
    specJumpsToB (targetIdx + sig.length) bs || specJumpsTo (targetIdx + sig.length) k

/-- Block-list companion of `specJumpsTo`. -/
def specJumpsToB {rs : List Ty} (targetIdx : Nat) : {s : List (List Ty)} → TBlocks rs s → Bool
  | _, .nil => false
  | _, .cons b bs => specJumpsTo targetIdx b || specJumpsToB targetIdx bs
end

/-- Evaluator environment for Phase 1 surviving-size estimation. -/
abbrev SpecSimEnv := Nat → Option ((t : Ty) × Val t)

/-- Look up an `Arg K t` in `SpecSimEnv`. -/
def specSimArg (env : SpecSimEnv) (nv : Nat) {t : Ty} : Arg K t → Option (Val t)
  | .imm c => some c
  | .var idx =>
    if idx < nv then
      match env (nv - 1 - idx) with
      | some ⟨t', v⟩ => castTy t' t v
      | none => none
    else none

/-- Look up all operands in `Tup (Arg K) ts`. -/
def specSimArgs (env : SpecSimEnv) (nv : Nat) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) => do
    let v ← specSimArg env nv a
    let vs ← specSimArgs env nv as
    pure (v, vs)

/-- Extend `SpecSimEnv` at `nv`. -/
def specSimPush (env : SpecSimEnv) (nv : Nat) (t : Ty) (v? : Option (Val t)) : SpecSimEnv :=
  fun k => if k == nv then v?.map fun v => ⟨t, v⟩ else env k

/-- Push `none`s for `dts` into `SpecSimEnv`. -/
def specSimPushNones (env : SpecSimEnv) (nv : Nat) : List Ty → SpecSimEnv
  | [] => env
  | t :: ts => specSimPushNones (specSimPush env nv t none) (nv + 1) ts

/-- Push `Tup Val dts` into `SpecSimEnv`. -/
def specSimPushVals (env : SpecSimEnv) (nv : Nat) : {ts : List Ty} → Tup Val ts → SpecSimEnv
  | [], () => env
  | t :: _, (v, vs) => specSimPushVals (specSimPush env nv t (some v)) (nv + 1) vs

/-- Evaluate a single `.let_` step in `SpecSimEnv` if inputs are constant. -/
def specSimLetStep (env : SpecSimEnv) (nv : Nat) :
    {sig dts : List Ty} → OpCode sig dts → Tup (Arg K) sig → Option (Tup Val dts)
  | _, _, .copy _, (a, ()) => (specSimArg env nv a).map fun v => (v, ())
  | _, _, .select _, (c, a, b, ()) =>
    match specSimArg env nv c with
    | some true => (specSimArg env nv a).map fun v => (v, ())
    | some false => (specSimArg env nv b).map fun v => (v, ())
    | none => none
  | _, _, code, args =>
    if isSpecFoldOp code then (specSimArgs env nv args).bind code.eval? else none

/-- Build initial `SpecSimEnv` setting parameter `p` (`u`) to `c`, all others `none`. -/
def initSpecSimEnv (p : Nat) (u : Ty) (c : Val u) : Nat → List Ty → SpecSimEnv
  | _, [] => fun _ => none
  | idx, t :: ts =>
    let v? : Option ((t' : Ty) × Val t') :=
      if idx == p then
        if h : t = u then some ⟨t, h ▸ c⟩ else none
      else none
    let rest := initSpecSimEnv p u c (idx + 1) ts
    fun k => if k == idx then v? else rest k

/-- Bounded head simulator checking if setting parameter `p` to `c` resolves at least one
`.jnz` branch (recursing across straight-line ops and dynamic `.jnz`s) and returning
`(resolved?, survivingNodes)`. -/
def simSpecSurviving {rs : List Ty} (fuel : Nat) (nv : Nat) (env : SpecSimEnv) :
    TFlat rs → Bool × Nat
  | .let_ (ts := dts) ⟨code, args⟩ k =>
    match fuel with
    | 0 => (false, 1 + specFlatSize k)
    | fuel' + 1 =>
      match specSimLetStep env nv code args with
      | some res => simSpecSurviving fuel' (nv + dts.length) (specSimPushVals env nv res) k
      | none =>
        let (res, sz) := simSpecSurviving fuel' (nv + dts.length) (specSimPushNones env nv dts) k
        (res, 1 + sz)
  | .load t _ k =>
    match fuel with
    | 0 => (false, 1 + specFlatSize k)
    | fuel' + 1 =>
      let (res, sz) := simSpecSurviving fuel' (nv + 1) (specSimPushNones env nv [t]) k
      (res, 1 + sz)
  | .store _ _ k =>
    match fuel with
    | 0 => (false, 1 + specFlatSize k)
    | fuel' + 1 =>
      let (res, sz) := simSpecSurviving fuel' nv env k
      (res, 1 + sz)
  | .call _ dts _ k =>
    match fuel with
    | 0 => (false, 1 + specFlatSize k)
    | fuel' + 1 =>
      let (res, sz) := simSpecSurviving fuel' (nv + dts.length) (specSimPushNones env nv dts) k
      (res, 1 + sz)
  | .jnz c t e =>
    match fuel with
    | 0 => (false, 1 + specFlatSize t + specFlatSize e)
    | fuel' + 1 =>
      match specSimArg env nv c with
      | some true =>
        let (_, sz) := simSpecSurviving fuel' nv env t
        (true, sz)
      | some false =>
        let (_, sz) := simSpecSurviving fuel' nv env e
        (true, sz)
      | none =>
        let (rt, szt) := simSpecSurviving fuel' nv env t
        let (re, sze) := simSpecSurviving fuel' nv env e
        (rt || re, 1 + szt + sze)
  | tf => (false, specFlatSize tf)

/-- Insert or increment `(v, 1)` in an association list `(Val u × Nat)`. -/
def addValCount {u : Ty} (v : Val u) : List (Val u × Nat) → List (Val u × Nat)
  | [] => [(v, 1)]
  | (w, cnt) :: rest =>
    if w == v then (w, cnt + 1) :: rest
    else (w, cnt) :: addValCount v rest

/-- Insert `(v, cnt, survSz)` descending by `cnt` into a small sorted list. -/
def insertDescCount {u : Ty} (e : Val u × Nat × Nat) :
    List (Val u × Nat × Nat) → List (Val u × Nat × Nat)
  | [] => [e]
  | x :: xs => if e.2.1 ≥ x.2.1 then e :: x :: xs else x :: insertDescCount e xs

/-- Choose the best `BlockSpecAct` for block `b` (`ts`) under incoming `calls` and size caps. -/
def chooseBlockSpecAct {rs : List Ty} (selfIdx : Nat) (ts : List Ty) (b : TFlat rs)
    (calls : List (List ArgValOpt)) : BlockSpecAct :=
  let total := calls.length
  if total == 0 then .keep
  else
    let bSize := specFlatSize b
    if bSize > 512 then .keep
    else
      let selfRec := specJumpsTo selfIdx b
      let rec tryParams (p : Nat) : List Ty → Option (BlockSpecAct × Nat)
        | [] => none
        | u :: rest =>
          let next := tryParams (p + 1) rest
          if !isSpecTy u then next
          else
            let imms : List (Val u) := calls.filterMap fun c =>
              match (c.drop p).headD none with
              | some ⟨t', v⟩ => castTy t' u v
              | none => none
            if imms.isEmpty then next
            else
              let counts := imms.foldl (fun acc v => addValCount v acc) []
              let resolving := counts.foldl (fun acc (v, cnt) =>
                let (res, survSz) := simSpecSurviving 12 ts.length (initSpecSimEnv p u v 0 ts) b
                if res then insertDescCount (v, cnt, survSz) acc else acc) []
              if resolving.isEmpty then next
              else
                let allImmCovered := total == imms.length && resolving.length == counts.length
                let (selfImm, _) := countSelfImmJumps selfIdx p b
                let cloneOk := fun ((_, cnt, survSz) : Val u × Nat × Nat) =>
                  survSz ≤ 16 || (cnt ≥ 2 && survSz ≤ 28) ||
                    (selfRec && selfImm > 0 && survSz ≤ 36)
                let candidates :=
                  if allImmCovered && resolving.length ≤ 3 then resolving
                  else resolving.filter cloneOk
                if candidates.isEmpty then next
                else
                  let maxClones := if allImmCovered then 3 else 2
                  let picked := candidates.take maxClones
                  let covered := picked.foldl (fun acc x => acc + x.2.1) 0
                  let keepOrig := total > covered
                  let addedSz := picked.foldl (fun acc x => acc + x.2.2) 0
                  let ok :=
                    if !keepOrig then
                      (picked.length == 1) ||
                      (picked.length == 2 && addedSz ≤ bSize + 24) ||
                      (picked.length == 3 && addedSz ≤ bSize + 32 && bSize ≤ 64)
                    else
                      (!selfRec || selfImm > 0) &&
                      addedSz ≤ 40 &&
                      picked.all cloneOk
                  if !ok then next
                  else
                    let score := covered * 100 - addedSz
                    let act := .spec p u (picked.map (·.1)) keepOrig
                    match next with
                    | none => some (act, score)
                    | some (act', score') =>
                      if score ≥ score' then some (act, score) else some (act', score')
      match tryParams 0 ts with
      | some (act, _) => act
      | none => .keep

mutual
/-- Top-down `O(N)` `TFlat` planner building a `SpecPlan` from precomputed `SpecStatTrie`. -/
def buildSpecPlan {rs : List Ty} (nl : Nat) (stats : SpecStatTrie) : TFlat rs → SpecPlan
  | .let_ _ k | .load _ _ k | .store _ _ k | .call _ _ _ k => .node1 (buildSpecPlan nl stats k)
  | .jnz _ t e => .node2 (buildSpecPlan nl stats t) (buildSpecPlan nl stats e)
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => .leaf
  | .group (sig := sig) bs k =>
    let nl' := nl + sig.length
    let (acts, pbs) := buildSpecPlanB nl nl' sig.length 0 stats bs
    .group acts pbs (buildSpecPlan nl' stats k)

/-- Block-list companion of `buildSpecPlan`. -/
def buildSpecPlanB {rs : List Ty} (nl nl' len idx : Nat) (stats : SpecStatTrie) :
    {s : List (List Ty)} → TBlocks rs s → List BlockSpecAct × SpecPlanB
  | _, .nil => ([], .nil)
  | ts :: _, .cons b bs =>
    let lvl := nl + idx
    let selfIdx := len - 1 - idx
    let act := chooseBlockSpecAct selfIdx ts b (stats.getD lvl [])
    let pb := buildSpecPlan nl' stats b
    let (acts, pbs) := buildSpecPlanB nl nl' len (idx + 1) stats bs
    (act :: acts, .cons pb pbs)
end

/-! ### Phase 2: Verified `O(N)` Constant-Arg Specialization Validator & Rewriter -/

/-- Transformed signature for one `.spec` block indexed directly on `specMember? p ty ts`. -/
@[reducible] def specMemberSig (ts : List Ty) (ty : Ty) (vals : List (Val ty)) (keepOrig : Bool) :
    Option (Member ty ts) → List (List Ty)
  | none => [ts]
  | some m => (if keepOrig then [ts] else []) ++ vals.map (fun _ => specEraseMem m)

/-- Transformed `.group` signature contribution for one block under `BlockSpecAct`. -/
@[reducible] def specActSig (ts : List Ty) : BlockSpecAct → List (List Ty)
  | .keep => [ts]
  | .spec p ty vals keepOrig => specMemberSig ts ty vals keepOrig (specMember? p ty ts)

/-- Compute transformed `.group` signature from `acts : List BlockSpecAct` and `sig`. -/
@[reducible] def specGroupSig : List BlockSpecAct → List (List Ty) → List (List Ty)
  | _, [] => []
  | [], ts :: sig => ts :: specGroupSig [] sig
  | a :: acts, ts :: sig => specActSig ts a ++ specGroupSig acts sig

/-- Single-pass PHOAS label representation for `rewriteSpecExpr` (also used at validation time). -/
inductive SpecL (L : List Ty → Type) : List Ty → Type
  | keep {ts : List Ty} (l : L ts) : SpecL L ts
  | spec {ts : List Ty} {ty : Ty} (m : Member ty ts) (orig? : Option (L ts))
      (clones : List (Val ty × L (specEraseMem m))) : SpecL L ts

/-- Validation-time label representation (`SpecL (fun _ => Unit)`). -/
abbrev SpecValidL : List Ty → Type := SpecL (fun _ => Unit)

/-- True iff `j : SpecL L ts` can emit a `.jump` for `args` without hitting `.hlt`. -/
def SpecL.canEmit {W : Ty → Type} {L : List Ty → Type} {ts : List Ty}
    (args : Tup (Arg W) ts) : SpecL L ts → Bool
  | .keep _ => true
  | .spec m orig? clones =>
    match specGetTupMem m args with
    | .imm c => clones.any (fun p => p.1 == c) || orig?.isSome
    | .var _ => orig?.isSome

/-- Emit a `.jump` through a `SpecL L ts` (falling back to `.hlt` only if `canEmit = false`). -/
def SpecL.emit {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (args : Tup (Arg V) ts) : SpecL L ts → Expr V L rs
  | .keep l => .jump l args
  | .spec m orig? clones =>
    match specGetTupMem m args with
    | .imm c =>
      match clones.find? (fun p => p.1 == c) with
      | some (_, lc) => .jump lc (specDropTupMem m args)
      | none =>
        match orig? with
        | some lo => .jump lo args
        | none => .hlt
    | .var _ =>
      match orig? with
      | some lo => .jump lo args
      | none => .hlt

/-- Tuple of immediate constants from `Tup Val ts`. -/
def specImmsTup {V : Ty → Type} : {ts : List Ty} → Tup Val ts → Tup (Arg V) ts
  | [], () => ()
  | _ :: _, (c, cs) => (.imm c, specImmsTup cs)

/-- Extract `Tup Val ts` iff all operands in `Tup (Arg V) ts` are immediates. -/
def specTupImms? {V : Ty → Type} : {ts : List Ty} → Tup (Arg V) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (.imm c, as) => (specTupImms? as).map (c, ·)
  | _ :: _, (.var _, _) => none

/-- Constant/copy/select reduction step over `Tup (Arg V) sig`. -/
def evalSpecLet? {V : Ty → Type} :
    {sig dts : List Ty} → OpCode sig dts → Tup (Arg V) sig → Option (Tup (Arg V) dts)
  | _, _, .copy _, (a, ()) => some (a, ())
  | _, _, .select _, (.imm true, a, _, ()) => some (a, ())
  | _, _, .select _, (.imm false, _, b, ()) => some (b, ())
  | _, _, code, args =>
    if isSpecFoldOp code then ((specTupImms? args).bind code.eval?).map specImmsTup else none

/-- Slice `Tup L (as ++ bs)` into `(headLabels, tailLabels)`. -/
def splitSpecLabelTup {L : List Ty → Type} : (as bs : List (List Ty)) → Tup L (as ++ bs) →
    Tup L as × Tup L bs
  | [], _, js => ((), js)
  | _ :: _, _, (j, js) =>
    let (hs, ts) := splitSpecLabelTup _ _ js
    ((j, hs), ts)

/-- Extract an optional label from a conditional singleton head of `Tup L`. -/
def splitOptSpecLabel {L : List Ty → Type} {ts : List Ty} :
    (b : Bool) → {rest : List (List Ty)} → Tup L ((if b then [ts] else []) ++ rest) →
    Option (L ts) × Tup L rest
  | true, _, (l, rest) => (some l, rest)
  | false, _, rest => (none, rest)

/-- Pair each constant value `v ∈ vals` with its corresponding allocated clone label. -/
def pairValsLabels {L : List Ty → Type} {ty : Ty} {ts' : List Ty} :
    (vals : List (Val ty)) → Tup L (vals.map (fun _ => ts')) → List (Val ty × L ts')
  | [], () => []
  | v :: vs, (l, ls) => (v, l) :: pairValsLabels vs ls

/-- Build `SpecL L ts` for `.spec`, indexed on `specMember? p ty ts`. -/
def mkSpecMemberLabel {L : List Ty → Type} (ts : List Ty) (ty : Ty) (vals : List (Val ty))
    (keepOrig : Bool) :
    (sp : Option (Member ty ts)) → Tup L (specMemberSig ts ty vals keepOrig sp) → SpecL L ts
  | none, (l, ()) => .keep l
  | some m, js =>
    let (orig?, clonesJs) := splitOptSpecLabel keepOrig js
    .spec m orig? (pairValsLabels vals clonesJs)

/-- Build `SpecL L ts` for one block given `act` and its allocated output labels. -/
def mkSpecActLabel {L : List Ty → Type} (ts : List Ty) :
    (act : BlockSpecAct) → Tup L (specActSig ts act) → SpecL L ts
  | .keep, (l, ()) => .keep l
  | .spec p ty vals keepOrig, js =>
    mkSpecMemberLabel ts ty vals keepOrig (specMember? p ty ts) js

/-- Build `Tup (SpecL L) sig` from allocated output labels `Tup L (specGroupSig acts sig)`. -/
def buildSpecLabels {L : List Ty → Type} :
    (acts : List BlockSpecAct) → (sig : List (List Ty)) → Tup L (specGroupSig acts sig) →
    Tup (SpecL L) sig
  | _, [], () => ()
  | [], _ :: sig, (j, js) => (.keep j, buildSpecLabels [] sig js)
  | a :: acts, ts :: sig, js =>
    let (headJs, tailJs) := splitSpecLabelTup (specActSig ts a) (specGroupSig acts sig) js
    (mkSpecActLabel ts a headJs, buildSpecLabels acts sig tailJs)

/-- Concatenate two `Blocks` lists. -/
def specBlocksAppend {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {s₁ s₂ : List (List Ty)} → Blocks V L rs s₁ → Blocks V L rs s₂ → Blocks V L rs (s₁ ++ s₂)
  | [], _, .nil, bs₂ => bs₂
  | _ :: _, _, .cons b bs₁, bs₂ => .cons b (specBlocksAppend bs₁ bs₂)

/-- Conditionally prepend a block. -/
def condConsSpecBlock {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty} (b : Bool)
    (blk : Unit → Tup V ts → Expr V L rs) {rest : List (List Ty)} (tl : Blocks V L rs rest) :
    Blocks V L rs ((if b then [ts] else []) ++ rest) :=
  match b with
  | true => .cons (blk ()) tl
  | false => tl

/-- Emit specialized blocks for `vals : List (Val ty)`. -/
def mapSpecBlocks {V : Ty → Type} {L : List Ty → Type} {rs ts' : List Ty} {ty : Ty} :
    (vals : List (Val ty)) → (Val ty → Tup V ts' → Expr V L rs) →
    Blocks V L rs (vals.map (fun _ => ts'))
  | [], _ => .nil
  | v :: vs, f => .cons (f v) (mapSpecBlocks vs f)

/-- Fallback `.hlt` blocks for mismatched plan branches rejected by `validateSpecPlan`. -/
def mkSpecHltBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (sig : List (List Ty)) → Blocks V L rs sig
  | [] => .nil
  | _ :: sig => .cons (fun _ => .hlt) (mkSpecHltBlocks sig)

/-- Emit block(s) for `.spec`, indexed on `specMember? p ty ts`. -/
def mkSpecCurBlocks {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty} {ty : Ty}
    (keepOrig : Bool) (vals : List (Val ty))
    (rwOrig : Tup V ts → Expr V L rs)
    (rwVal : (m : Member ty ts) → Val ty → Tup V (specEraseMem m) → Expr V L rs) :
    (sp : Option (Member ty ts)) →
    Blocks V L rs (specMemberSig ts ty vals keepOrig sp)
  | none => .cons rwOrig .nil
  | some m => condConsSpecBlock keepOrig (fun () => rwOrig) (mapSpecBlocks vals (rwVal m))

mutual
/-- Single-pass `O(N)` validator for `SpecPlan`, verifying structure and checking every
reachable `.jump` has `j.canEmit (flattenArgs args) = true`. -/
def validateSpecPlan {rs : List Ty} : SpecPlan → Expr (Arg UnitV) SpecValidL rs → Bool
  | .node1 pk, .let_ (ts := dts) ⟨code, args⟩ k =>
    let args' := flattenArgs args
    match evalSpecLet? code args' with
    | some out => validateSpecPlan pk (k out)
    | none => validateSpecPlan pk (k (toArgTup (Tup.units dts)))
  | .node1 pk, .load _ _ k => validateSpecPlan pk (k (.var ()))
  | .node1 pk, .store _ _ k => validateSpecPlan pk k
  | .node1 pk, .call _ (bs := bs) _ k => validateSpecPlan pk (k (toArgTup (Tup.units bs)))
  | .node2 pt pe, .jnz c t e =>
    match flattenArg c with
    | .imm true => validateSpecPlan pt t
    | .imm false => validateSpecPlan pe e
    | .var () => validateSpecPlan pt t && validateSpecPlan pe e
  | .leaf, .jump j args => j.canEmit (flattenArgs args)
  | .leaf, .ret _ | .leaf, .exit _ _ | .leaf, .hlt => true
  | .group acts pbs pk, .group (sig := sig) bodies k =>
    let ls := buildSpecLabels acts sig (Tup.units (specGroupSig acts sig))
    validateSpecBlocks acts pbs (bodies ls) && validateSpecPlan pk (k ls)
  | _, _ => false

/-- Validate block branches under `pbs` matching `rewriteSpecBlocks`. -/
def validateSpecBlocks {rs : List Ty} :
    (acts : List BlockSpecAct) → (pbs : SpecPlanB) → {sig : List (List Ty)} →
    Blocks (Arg UnitV) SpecValidL rs sig → Bool
  | [], .nil, [], .nil => true
  | a :: acts, .cons pb pbs, ts :: _, .cons b bs =>
    let bodyOk := match a with
      | .keep => validateSpecPlan pb (b (toArgTup (Tup.units ts)))
      | .spec p ty vals keepOrig =>
        match specMember? p ty ts with
        | none => validateSpecPlan pb (b (toArgTup (Tup.units ts)))
        | some m =>
          (!keepOrig || validateSpecPlan pb (b (toArgTup (Tup.units ts)))) &&
          let base := toArgTup (Tup.units (specEraseMem m))
          vals.all (fun v => validateSpecPlan pb (b (specInsertTupMem m (.imm v) base)))
    bodyOk && validateSpecBlocks acts pbs bs
  | _, _, _, _ => false
end

mutual
/-- Single-pass verified PHOAS rewriter for constant-arg join specialization. -/
def rewriteSpecExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    SpecPlan → Expr (Arg V) (SpecL L) rs → Expr V L rs
  | .node1 pk, .let_ ⟨code, args⟩ k =>
    let args' := flattenArgs args
    match evalSpecLet? code args' with
    | some out => rewriteSpecExpr pk (k out)
    | none => .let_ ⟨code, args'⟩ fun xs => rewriteSpecExpr pk (k (toArgTup xs))
  | .node1 pk, .load t a k =>
    .load t (flattenArg a) fun v => rewriteSpecExpr pk (k (.var v))
  | .node1 pk, .store v a k =>
    .store (flattenArg v) (flattenArg a) (rewriteSpecExpr pk k)
  | .node1 pk, .call f args k =>
    .call f (flattenArgs args) fun xs => rewriteSpecExpr pk (k (toArgTup xs))
  | .node2 pt pe, .jnz c t e =>
    match flattenArg c with
    | .imm true => rewriteSpecExpr pt t
    | .imm false => rewriteSpecExpr pe e
    | .var v => .jnz (.var v) (rewriteSpecExpr pt t) (rewriteSpecExpr pe e)
  | .leaf, .jump j args => j.emit (flattenArgs args)
  | .leaf, .ret vs => .ret (flattenArgs vs)
  | .leaf, .exit f args => .exit f (flattenArgs args)
  | .leaf, .hlt => .hlt
  | .group acts pbs pk, .group (sig := sig) bodies k =>
    .group (sig := specGroupSig acts sig)
      (fun Js =>
        let ls := buildSpecLabels acts sig Js
        rewriteSpecBlocks acts pbs (bodies ls))
      (fun Js =>
        let ls := buildSpecLabels acts sig Js
        rewriteSpecExpr pk (k ls))
  | _, _ => .hlt

/-- Emit specialized/kept blocks under `acts` and `pbs`. -/
def rewriteSpecBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (acts : List BlockSpecAct) → (pbs : SpecPlanB) → {sig : List (List Ty)} →
    Blocks (Arg V) (SpecL L) rs sig → Blocks V L rs (specGroupSig acts sig)
  | acts, _, [], .nil => mkSpecHltBlocks (specGroupSig acts [])
  | [], _, ts :: sig, .cons _ _ => mkSpecHltBlocks (specGroupSig [] (ts :: sig))
  | a :: acts, .nil, ts :: sig, .cons _ _ =>
    mkSpecHltBlocks (specGroupSig (a :: acts) (ts :: sig))
  | a :: acts, .cons pb pbs, ts :: _, .cons b bs =>
    let cur : Blocks V L rs (specActSig ts a) := match a with
      | .keep => .cons (fun xs => rewriteSpecExpr pb (b (toArgTup xs))) .nil
      | .spec p ty vals keepOrig =>
        mkSpecCurBlocks keepOrig vals
          (fun xs => rewriteSpecExpr pb (b (toArgTup xs)))
          (fun m v xs => rewriteSpecExpr pb (b (specInsertTupMem m (.imm v) (toArgTup xs))))
          (specMember? p ty ts)
    specBlocksAppend cur (rewriteSpecBlocks acts pbs bs)
end

end TailDup

open TailDup

/-- Apply a precomputed `DupPlan` to a closed `Func` if it passes linear `validatePlan`. -/
def Func.tailDupWithPlan {as rs : List Ty} (plan : DupPlan) (f : Func as rs) : Func as rs :=
  if validatePlan plan (f UnitV BoolL (Tup.units as)) then
    fun V L xs => rewriteExpr plan (f (Arg V) (DupL V L rs) (toArgTup xs))
  else
    f

/-- Single `O(N)` pass of tiny join/tail block duplication on a closed `Func`. -/
def Func.tailDupOnce {as rs : List Ty} (f : Func as rs) (cfg : TailDupConfig := {}) :
    Func as rs × Bool :=
  let tf := reifyFunc f
  let (plan, info) := buildPlan cfg 0 tf
  if info.changed then
    (Func.tailDupWithPlan plan (denoteFunc tf), true)
  else
    (denoteFunc tf, false)

/-- Bounded-iteration tail-duplication loop on a closed `Func`, exiting early at fixpoint. -/
def Func.tailDupLoop {as rs : List Ty} (cfg : TailDupConfig) : Nat → Func as rs → Func as rs
  | 0, f => f
  | fuel + 1, f =>
    let (f', ch) := Func.tailDupOnce f cfg
    if ch then Func.tailDupLoop cfg fuel f' else f'

/-- Apply a precomputed `SpecPlan` to a closed `Func` if it passes linear `validateSpecPlan`. -/
def Func.constSpecWithPlan {as rs : List Ty} (plan : SpecPlan) (f : Func as rs) : Func as rs :=
  if validateSpecPlan plan (f (Arg UnitV) SpecValidL (toArgTup (Tup.units as))) then
    fun V L xs => rewriteSpecExpr plan (f (Arg V) (SpecL L) (toArgTup xs))
  else
    f

/-- Single `O(N)` pass of constant-arg join specialization on a closed `Func`. -/
def Func.constSpecOnce {as rs : List Ty} (f : Func as rs) : Func as rs × Bool :=
  let tf := reifyFunc f
  let stats := collectSpecStats 0 .empty tf
  let plan := buildSpecPlan 0 stats tf
  if plan.hasChanges then
    (Func.constSpecWithPlan plan (denoteFunc tf), true)
  else
    (denoteFunc tf, false)

/-- Bounded-iteration constant-arg join specialization loop, returning `(f', anyChanged)`. -/
def Func.constSpecLoop {as rs : List Ty} : Nat → Func as rs → Func as rs × Bool
  | 0, f => (f, false)
  | fuel + 1, f =>
    let (f', ch) := Func.constSpecOnce f
    if ch then
      let (f'', _) := Func.constSpecLoop fuel f'
      (f'', true)
    else
      (f', false)

/-- Verified tiny join/tail block duplication (`Func.tailDup`): duplicates tiny `≤ 2`-instruction
blocks terminating in `.jump`/`.ret` with `≤ 2` predecessors directly into their callers,
then performs constant-arg join specialization (when `cfg.constSpec = true`) with a final
cleanup `tailDupOnce` pass if any specializations occurred. -/
def Func.tailDup {as rs : List Ty} (f : Func as rs) (cfg : TailDupConfig := {}) : Func as rs :=
  let f1 := Func.tailDupLoop cfg cfg.maxIters f
  if cfg.constSpec then
    let (f2, ch) := Func.constSpecLoop cfg.constSpecIters f1
    if ch then (Func.tailDupOnce f2 cfg).1 else f2
  else f1

/-- Named-function wrapper for `Func.tailDup`, preserving metadata. -/
def Fn.tailDup (fn : Fn) (cfg : TailDupConfig := {}) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.tailDup fn.body cfg⟩

attribute [irreducible] Func.tailDup

end LeanQbe.T
