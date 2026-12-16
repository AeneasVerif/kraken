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
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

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
  maxLatchPreds : Nat := 2
  /-- Allow duplicating a multi-pred `.jnz` latch when any incoming edge is a bare `.jnz` arm
  (e.g., an OOB-skip or early-`continue` guard). -/
  allowBareJnzLatch : Bool := false
  /-- Require `.jnz` latch candidates to target an enclosing self-loop header block. -/
  requireLoopHdr : Bool := true
  /-- Allow duplicating multi-arm `selectConst` (`cneg`/`csel`) compare-join blocks. -/
  allowSelCmpJoin : Bool := true
  /-- Specialize multi-caller / self-recursive join blocks on constant parameters
  that resolve a `.jnz`. -/
  constSpec : Bool := true
  /-- Maximum constant-arg join specialization iterations (`constSpecOnce`). -/
  constSpecIters : Nat := 2

/-- Default tail-duplication configuration (`≤ 2` instrs, `≤ 2` preds, `.jmp`/`.ret`). -/
def defaultConfig : TailDupConfig := {}

set_option genCtorIdx true in
/-- Per-block action inside a `.group` node. -/
inductive DupAct : Type
  | keep
  | dup
  | drop
  deriving DecidableEq

mutual
/-- Structural tail-duplication plan tree mirroring an `Expr` / `TFlat`. -/
inductive DupPlan : Type
  | leaf
  | node1 (k : DupPlan)
  | node2 (t e : DupPlan)
  | group (acts : List DupAct) (bs : DupPlanB) (k : DupPlan)

/-- Block-list companion of `DupPlan`. -/
inductive DupPlanB : Type
  | nil
  | cons (b : DupPlan) (bs : DupPlanB)
end

mutual
/-- True iff `plan` drops or duplicates at least one block. -/
def DupPlan.hasChanges (p : DupPlan) : Bool :=
  DupPlan.casesOn (motive_1 := fun _ => Bool) p false
    (fun k => k.hasChanges)
    (fun t e => t.hasChanges || e.hasChanges)
    (fun acts bs k =>
      acts.any (fun a => DupAct.casesOn a false true true) || bs.hasChanges || k.hasChanges)
termination_by structural p

/-- Block-list companion of `DupPlan.hasChanges`. -/
def DupPlanB.hasChanges (bs : DupPlanB) : Bool :=
  DupPlanB.casesOn (motive_2 := fun _ => Bool) bs false fun b rest =>
    b.hasChanges || rest.hasChanges
termination_by structural bs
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
  else Option.casesOn (m.trie.find? lvl)
    ⟨m.trie.insert lvl cnt, lvl :: m.keys, m.card + 1⟩
    fun cur => ⟨m.trie.insert lvl (cur + cnt), m.keys, m.card⟩

/-- Erase all label levels in `[lo, lo + len)` from `m`. -/
def JumpMap.eraseRange (m : JumpMap) (lo len : Nat) : JumpMap :=
  if m.card == 0 || len == 0 then m
  else
    let rec go (t : Trie Nat) (cur rem : Nat) : Trie Nat :=
      Nat.casesOn rem t fun rem' =>
        let t' := if (t.find? cur).isSome then t.erase cur else t
        go t' (cur + 1) rem'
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
      Option.casesOn (small.trie.find? k) acc fun c => acc.add k c) big

/-- Add `factor` copies of `src` into `dst`. -/
def JumpMap.addScaled (dst src : JumpMap) (factor : Nat) : JumpMap :=
  if factor == 0 || src.card == 0 then dst
  else if factor == 1 && dst.card == 0 then src
  else src.keys.foldl (fun acc k =>
    Option.casesOn (src.trie.find? k) acc fun c => acc.add k (c * factor)) dst

/-- Collect local label levels in `[lo, lo + len)` with nonzero jump count in `m`. -/
def collectLocal (lo len : Nat) (m : JumpMap) : List Nat :=
  let rec go (cur rem : Nat) (acc : List Nat) : List Nat :=
    Nat.casesOn rem acc fun rem' =>
      let acc' := if m.get cur > 0 then cur :: acc else acc
      go (cur + 1) rem' acc'
  go lo len []

/-- Post-simplification bottom-up summary of a `TFlat` subtree. -/
structure PlanInfo where
  jumps : JumpMap
  bareJnzJumps : JumpMap := .empty
  tailInstrs? : Option Nat
  changed : Bool

/-- Record a direct `.jump j _` arm of a `.jnz` into `bareJnzJumps`. -/
def bareJumpOf {rs : List Ty} (nl : Nat) (tf : TFlat rs) : JumpMap :=
  TFlat.casesOn (motive_1 := fun _ => JumpMap) tf
    (fun _ _ => .empty) (fun _ _ => .empty) (fun _ _ => .empty) (fun _ _ _ => .empty)
    (fun _ _ _ => .empty) (fun _ _ _ _ _ _ => .empty) (fun _ _ _ _ _ _ => .empty)
    (fun _ _ _ _ _ => .empty) (fun _ _ _ _ _ => .empty) (fun _ _ _ => .empty)
    (fun j _ => if j < nl then JumpMap.singleton (nl - 1 - j) else .empty)
    (fun _ => .empty) (fun _ _ _ => .empty) .empty (fun _ _ => .empty)

/-- Build `(blockId, localSuccs)` adjacency list from precomputed block summaries. -/
def buildAdj (lo len id : Nat) (bis : List PlanInfo) : List (Nat × List Nat) :=
  List.casesOn bis [] fun bi rest =>
    (id, collectLocal lo len bi.jumps) :: buildAdj lo len (id + 1) rest
termination_by structural bis

/-- Accumulate jump counts from all reachable blocks plus entry `ik`. -/
def mergeReachJumps (nl : Nat) (dropDead : Bool) (reach : List Nat)
    (idx : Nat) (bis : List PlanInfo) (acc : JumpMap) : JumpMap :=
  List.casesOn bis acc fun bi rest =>
    let isReach := !dropDead || reach.contains (nl + idx)
    let acc' := if isReach then acc.merge bi.jumps else acc
    mergeReachJumps nl dropDead reach (idx + 1) rest acc'
termination_by structural bis

/-- Accumulate bare `.jnz`-arm jump counts from all reachable blocks plus entry `ik`. -/
def mergeReachBareJumps (nl : Nat) (dropDead : Bool) (reach : List Nat)
    (idx : Nat) (bis : List PlanInfo) (acc : JumpMap) : JumpMap :=
  List.casesOn bis acc fun bi rest =>
    let isReach := !dropDead || reach.contains (nl + idx)
    let acc' := if isReach then acc.merge bi.bareJnzJumps else acc
    mergeReachBareJumps nl dropDead reach (idx + 1) rest acc'
termination_by structural bis

/-- Pure opcodes safe for compile-time constant folding during join specialization. -/
def isSpecFoldOp {sig rs : List Ty} (code : OpCode sig rs) : Bool :=
  let nf (t : Ty) : Bool := !t.hasFloat
  let f1 {α : Type} : α → Bool := fun _ => false
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  let f3 {α β γ : Type} : α → β → γ → Bool := fun _ _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    (fun _ => true) nf nf nf nf nf nf nf nf f2
    nf nf nf nf nf f1 f1 f1 f1 f1 f1 f1 f1
    (fun _ t _ _ => nf t) nf (fun _ _ _ => false)
    Nat.ble Nat.ble (fun m n => Nat.ble n m) (fun _ => true)
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f2 f2 (fun _ _ _ => false)
    f2 f1 f2 f2 false false false f2 f1 f2 f3 f3 f2 f2
    f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false)
    f2 f2 f2 f2 f2 f2 f1 f1

/-- Only `.bool` and `.bits w` parameters are eligible for specialization. -/
def isSpecTy (t : Ty) : Bool :=
  Ty.casesOn t true (fun _ => true) (fun _ => false) (fun _ _ => false)

/-- Two-valued constant provenance `(ty, tVal, fVal)` for `select (.bits w) c (.imm k1) (.imm k2)`
and `ofBool w c` bindings in `TFlat`. -/
abbrev SelConstEntry := (t : Ty) × Val t × Val t

/-- Local binder-level `Trie` mapping `vd` (`0` at `TFlat` root) to `SelConstEntry`. -/
abbrev SelConstEnv := Trie SelConstEntry

/-- Incoming `.jump` argument summary: dynamic variable, immediate constant, or 2-valued
`selectConst` (`cneg` / `ofBool`) variable. -/
inductive ArgValOpt : Type
  | dyn
  | imm (t : Ty) (v : Val t)
  | selConst (t : Ty) (v1 v2 : Val t)

/-- True iff `a` carries 2-valued `selectConst` provenance. -/
def ArgValOpt.isSelConst (a : ArgValOpt) : Bool :=
  ArgValOpt.casesOn a false (fun _ _ => false) fun _ _ _ => true

mutual
/-- Per-`.group` exact incoming `.jump` argument summaries mirroring `TFlat` structure (avoiding
sibling `.group` level collisions at identical nesting depths `nl`). -/
inductive SpecStatTree : Type
  | empty
  | node1 (k : SpecStatTree)
  | node2 (t e : SpecStatTree)
  | group (blkCalls : List (List (List ArgValOpt))) (bs : SpecStatTreeB) (k : SpecStatTree)

/-- Block-list companion of `SpecStatTree`. -/
inductive SpecStatTreeB : Type
  | nil
  | cons (b : SpecStatTree) (bs : SpecStatTreeB)
end

/-- Alias preserved for `OptFlatBranch` compatibility (`collectSpecStats` / `buildSpecPlan`). -/
abbrev SpecStatTrie := SpecStatTree

/-- Scoped bottom-up jump-call map with small-to-large merge and range erasure. -/
structure CallMap where
  trie : Trie (List (List ArgValOpt))
  keys : List Nat
  card : Nat

def CallMap.empty : CallMap := ⟨.empty, [], 0⟩

def CallMap.singleton (lvl : Nat) (args : List ArgValOpt) : CallMap :=
  ⟨Trie.empty.insert lvl [args], [lvl], 1⟩

def CallMap.get (m : CallMap) (lvl : Nat) : List (List ArgValOpt) :=
  m.trie.getD lvl []

def CallMap.addList (m : CallMap) (lvl : Nat) (cs : List (List ArgValOpt)) : CallMap :=
  if cs.isEmpty then m
  else Option.casesOn (m.trie.find? lvl)
    ⟨m.trie.insert lvl cs, lvl :: m.keys, m.card + 1⟩
    fun cur => ⟨m.trie.insert lvl (cs ++ cur), m.keys, m.card⟩

def CallMap.merge (a b : CallMap) : CallMap :=
  if a.card == 0 then b
  else if b.card == 0 then a
  else
    let (small, big) := if a.card ≤ b.card then (a, b) else (b, a)
    small.keys.foldl (fun acc k =>
      Option.casesOn (small.trie.find? k) acc fun cs => acc.addList k cs) big

def CallMap.eraseRange (m : CallMap) (lo len : Nat) : CallMap :=
  if m.card == 0 || len == 0 then m
  else
    let rec go (t : Trie (List (List ArgValOpt))) (cur rem : Nat) :
        Trie (List (List ArgValOpt)) :=
      Nat.casesOn rem t fun rem' =>
        let t' := if (t.find? cur).isSome then t.erase cur else t
        go t' (cur + 1) rem'
    let keys' := m.keys.filter fun k => !(lo ≤ k && k < lo + len)
    if keys'.isEmpty then .empty
    else ⟨go m.trie lo len, keys', keys'.length⟩

def readGroupCalls (nl len : Nat) (m : CallMap) : List (List (List ArgValOpt)) :=
  Nat.casesOn len [] fun len' => m.get nl :: readGroupCalls (nl + 1) len' m
termination_by structural len

/-- Record 2-valued constant provenance for `select (.bits w) c (.imm v1) (.imm v2)`, `ofBool w c`,
and `.copy` chains at local binder depth `vd`. -/
def extendSelConstEnv (vd : Nat) (env : SelConstEnv) {sig dts : List Ty}
    (code : OpCode sig dts) (args : Tup (Arg K) sig) : SelConstEnv :=
  let d1t : ∀ t, Tup (Arg K) [t] → SelConstEnv := fun _ _ => env
  let d2t : ∀ t, Tup (Arg K) [t, t] → SelConstEnv := fun _ _ => env
  let d1n : ∀ n, Tup (Arg K) [.bits n] → SelConstEnv := fun _ _ => env
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → SelConstEnv := fun _ _ => env
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → SelConstEnv := fun _ _ => env
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → SelConstEnv := fun _ _ _ => env
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → SelConstEnv := fun _ _ _ => env
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → SelConstEnv := fun _ _ => env
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → SelConstEnv) code
    (fun _ a =>
      Arg.casesOn a.1
        (fun idx =>
          if idx < vd then Option.casesOn (env.find? (vd - 1 - idx)) env (env.insert vd) else env)
        fun _ => env)
    d2t d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => env)
    d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun _ _ _ _ _ => env)
    (fun t => Ty.casesOn (motive := fun u => Tup (Arg K) [.bool, u, u] → SelConstEnv) t
      (fun _ => env)
      (fun w a =>
        Arg.casesOn a.2.1 (fun _ => env) fun v1 =>
          Arg.casesOn a.2.2.1 (fun _ => env) fun v2 => env.insert vd ⟨.bits w, v1, v2⟩)
      (fun _ _ => env) (fun _ _ _ => env))
    (fun _ _ _ _ => env) dExt dExt dExt
    (fun w _ => if 0 < w then env.insert vd ⟨.bits w, BitVec.ofNat w 1, 0#w⟩ else env)
    dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => env) (fun _ _ _ => env) (fun _ _ _ _ => env)
    (fun _ _ _ => env) d2t d2ti d2ti (fun _ => env)
    (fun _ => env) (fun _ => env) (fun _ _ _ => env) (fun _ _ => env) (fun _ _ _ => env)
    (fun _ _ _ _ => env) (fun _ _ _ _ => env) d2ti (fun _ _ _ => env) d2t
    d2t d2t d2t (fun _ _ => env) d1t d1t d1t (fun _ _ _ _ _ => env) (fun _ _ _ => env)
    (fun _ _ _ => env) (fun _ _ _ => env) (fun _ _ _ => env) (fun _ _ _ => env)
    (fun _ _ _ => env) (fun _ _ => env) d1t
    args

/-- Summarize one `.jump` operand at local binder depth `vd` under `SelConstEnv`. -/
def argToValOpt (vd : Nat) (env : SelConstEnv) {t : Ty} (a : Arg K t) : ArgValOpt :=
  Arg.casesOn a
    (fun idx =>
      if idx < vd then
        Option.casesOn (env.find? (vd - 1 - idx)) .dyn fun e =>
          match tyDecEq e.1 t with
          | isTrue h => .selConst t (h ▸ e.2.1) (h ▸ e.2.2)
          | isFalse _ => .dyn
      else .dyn)
    fun v => .imm t v

/-- Extract `List ArgValOpt` from `Tup (Arg K) ts` under `(vd, env)`. -/
def tupToArgOpts (vd : Nat) (env : SelConstEnv) {ts : List Ty} :
    Tup (Arg K) ts → List ArgValOpt :=
  List.casesOn (motive := fun s => Tup (Arg K) s → List ArgValOpt) ts (fun _ => []) fun _ _ xs =>
    argToValOpt vd env xs.1 :: tupToArgOpts vd env xs.2
termination_by structural ts

mutual
/-- Build scoped `SpecStatTree` bottom-up while tracking top-down `(vd, SelConstEnv)` and `nl`. -/
def collectSpecTreeAux {rs : List Ty} (vd : Nat) (env : SelConstEnv) (nl : Nat)
    (tf : TFlat rs) : SpecStatTree × CallMap :=
  TFlat.casesOn (motive_1 := fun _ => SpecStatTree × CallMap) tf
    (fun {dts} op k =>
      let (sk, m) :=
        collectSpecTreeAux (vd + dts.length) (extendSelConstEnv vd env op.code op.args) nl k
      (.node1 sk, m))
    (fun _ k => let (sk, m) := collectSpecTreeAux (vd + 1) env nl k; (.node1 sk, m))
    (fun _ k => let (sk, m) := collectSpecTreeAux (vd + 1) env nl k; (.node1 sk, m))
    (fun _ _ k => let (sk, m) := collectSpecTreeAux (vd + 1) env nl k; (.node1 sk, m))
    (fun _ _ k => let (sk, m) := collectSpecTreeAux vd env nl k; (.node1 sk, m))
    (fun _ _ bs _ k _ =>
      let (sk, m) := collectSpecTreeAux (vd + bs.length) env nl k; (.node1 sk, m))
    (fun _ _ bs _ _ k =>
      let (sk, m) := collectSpecTreeAux (vd + bs.length) env nl k; (.node1 sk, m))
    (fun _ _ bs _ k =>
      let (sk, m) := collectSpecTreeAux (vd + bs.length) env nl k; (.node1 sk, m))
    (fun _ _ ts body k =>
      let (sb, _) := collectSpecTreeAux (vd + 1) env 1 body
      let (sk, mk) := collectSpecTreeAux (vd + ts.length) env nl k
      (.node2 sb sk, mk))
    (fun _ t e =>
      let (st, mt) := collectSpecTreeAux vd env nl t
      let (se, me) := collectSpecTreeAux vd env nl e
      (.node2 st se, mt.merge me))
    (fun j args =>
      if j < nl then (.empty, CallMap.singleton (nl - 1 - j) (tupToArgOpts vd env args))
      else (.empty, .empty))
    (fun _ => (.empty, .empty)) (fun _ _ _ => (.empty, .empty)) (.empty, .empty)
    (fun {sig} bs k =>
      let len := sig.length
      let nl' := nl + len
      let (sbs, mb) := collectSpecTreeAuxB vd env nl' bs
      let (sk, mk) := collectSpecTreeAux vd env nl' k
      let mAll := mb.merge mk
      let gCalls := readGroupCalls nl len mAll
      (.group gCalls sbs sk, mAll.eraseRange nl len))
termination_by structural tf

/-- Block-list companion of `collectSpecTreeAux`. -/
def collectSpecTreeAuxB {rs : List Ty} (vd : Nat) (env : SelConstEnv) (nl : Nat)
    {s : List (List Ty)} (bs : TBlocks rs s) : SpecStatTreeB × CallMap :=
  TBlocks.casesOn (motive_2 := fun _ _ => SpecStatTreeB × CallMap) bs (.nil, .empty)
    fun {ts} {_} b rest =>
      let (sb, mb) := collectSpecTreeAux (vd + ts.length) env nl b
      let (sbs, mbs) := collectSpecTreeAuxB vd env nl rest
      (.cons sb sbs, mb.merge mbs)
termination_by structural bs
end

/-- Collect scoped per-`.group` incoming `.jump` argument summaries across `TFlat`. -/
def collectSpecStats {rs : List Ty} (nl : Nat) (_acc : SpecStatTrie) (tf : TFlat rs) :
    SpecStatTrie :=
  (collectSpecTreeAux 0 .empty nl tf).1

mutual
/-- Exact AST node count of `TFlat rs`. -/
def specFlatSize {rs : List Ty} (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun _ k => 1 + specFlatSize k) (fun _ k => 1 + specFlatSize k) (fun _ k => 1 + specFlatSize k)
    (fun _ _ k => 1 + specFlatSize k) (fun _ _ k => 1 + specFlatSize k)
    (fun _ _ _ _ k _ => 1 + specFlatSize k) (fun _ _ _ _ _ k => 1 + specFlatSize k)
    (fun _ _ _ _ k => 1 + specFlatSize k)
    (fun _ _ _ body k => 1 + specFlatSize body + specFlatSize k)
    (fun _ t e => 1 + specFlatSize t + specFlatSize e)
    (fun _ _ => 1) (fun _ => 1) (fun _ _ _ => 1) 1
    (fun bs k => 1 + specBlocksSize bs + specFlatSize k)
termination_by structural tf

/-- Block-list companion of `specFlatSize`. -/
def specBlocksSize {rs : List Ty} {s : List (List Ty)} (bs : TBlocks rs s) : Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat) bs 0 fun b rest =>
    specFlatSize b + specBlocksSize rest
termination_by structural bs
end

/-- Evaluator environment for Phase 1 surviving-size estimation. -/
abbrev SpecSimEnv := Nat → Option ((t : Ty) × Val t)

/-- Look up an `Arg K t` in `SpecSimEnv`. -/
def specSimArg (env : SpecSimEnv) (nv : Nat) {t : Ty} (a : Arg K t) : Option (Val t) :=
  Arg.casesOn a
    (fun idx =>
      if idx < nv then Option.casesOn (env (nv - 1 - idx)) none fun p => castTy p.1 t p.2
      else none)
    some

/-- Look up all operands in `Tup (Arg K) ts`. -/
def specSimArgs (env : SpecSimEnv) (nv : Nat) {ts : List Ty} :
    Tup (Arg K) ts → Option (Tup Val ts) :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Option (Tup Val s)) ts (fun _ => some ())
    fun _ _ xs =>
      Option.casesOn (specSimArg env nv xs.1) none fun v =>
        Option.casesOn (specSimArgs env nv xs.2) none fun vs => some (v, vs)
termination_by structural ts

/-- Extend `SpecSimEnv` at `nv`. -/
def specSimPush (env : SpecSimEnv) (nv : Nat) (t : Ty) (v? : Option (Val t)) : SpecSimEnv :=
  fun k => if k == nv then v?.map fun v => ⟨t, v⟩ else env k

/-- Push `none`s for `dts` into `SpecSimEnv`. -/
def specSimPushNones (env : SpecSimEnv) (nv : Nat) (ts : List Ty) : SpecSimEnv :=
  List.casesOn ts env fun t rest => specSimPushNones (specSimPush env nv t none) (nv + 1) rest
termination_by structural ts

/-- Push `Tup Val dts` into `SpecSimEnv`. -/
def specSimPushVals (env : SpecSimEnv) (nv : Nat) {ts : List Ty} : Tup Val ts → SpecSimEnv :=
  List.casesOn (motive := fun s => Tup Val s → SpecSimEnv) ts (fun _ => env) fun t _ xs =>
    specSimPushVals (specSimPush env nv t (some xs.1)) (nv + 1) xs.2
termination_by structural ts

/-- Evaluate a single `.let_` step in `SpecSimEnv` if inputs are constant. -/
def specSimLetStep (env : SpecSimEnv) (nv : Nat) {sig dts : List Ty}
    (code : OpCode sig dts) (args : Tup (Arg K) sig) : Option (Tup Val dts) :=
  let fb {s r : List Ty} (c : OpCode s r) (a : Tup (Arg K) s) : Option (Tup Val r) :=
    if isSpecFoldOp c then (specSimArgs env nv a).bind c.eval? else none
  OpCode.casesOn (motive := fun s r _ => OpCode s r → Tup (Arg K) s → Option (Tup Val r)) code
    (fun _ _ a => (specSimArg env nv a.1).map fun v => (v, ()))
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ _ _ _ => fb)
    (fun _ _ a =>
      Option.casesOn (specSimArg env nv a.1) none fun bv =>
        (specSimArg env nv (if bv then a.2.1 else a.2.2.1)).map fun v => (v, ()))
    (fun _ _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ _ => fb)
    (fun _ _ => fb) (fun _ _ _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ _ => fb) (fun _ _ => fb)
    fb fb fb (fun _ _ => fb) (fun _ => fb) (fun _ _ => fb) (fun _ _ _ => fb) (fun _ _ _ => fb)
    (fun _ _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ _ _ _ => fb) (fun _ _ => fb)
    (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ => fb)
    (fun _ => fb)
    code args

/-- Build initial `SpecSimEnv` setting parameter `p` (`u`) to `c`, all others `none`. -/
def initSpecSimEnv (p : Nat) (u : Ty) (c : Val u) (idx : Nat) (ts : List Ty) : SpecSimEnv :=
  List.casesOn ts (fun _ => none) fun t rest =>
    let v? : Option ((t' : Ty) × Val t') :=
      if idx == p then
        if h : t = u then some ⟨t, h ▸ c⟩ else none
      else none
    let tl := initSpecSimEnv p u c (idx + 1) rest
    fun k => if k == idx then v? else tl k
termination_by structural ts

/-- Detailed outcome of simulating a candidate join block under a fixed constant parameter. -/
structure SimOutcome where
  resJnz : Bool
  resSel : Bool
  survSz : Nat
  condPath : List Bool

/-- Check whether `op` is a `.select t c a b` with constant condition `c` under `(env, nv)`. -/
def simSelectCond? (env : SpecSimEnv) (nv : Nat) {dts : List Ty} (op : Op K dts) :
    Option (Bool × SpecSimEnv) :=
  let d1t : ∀ t, Tup (Arg K) [t] → Option (Bool × SpecSimEnv) := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option (Bool × SpecSimEnv) := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option (Bool × SpecSimEnv) := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option (Bool × SpecSimEnv) := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option (Bool × SpecSimEnv) :=
    fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option (Bool × SpecSimEnv) := fun _ _ _ => none
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → Option (Bool × SpecSimEnv) := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option (Bool × SpecSimEnv) :=
    fun _ _ => none
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Option (Bool × SpecSimEnv)) op.code
    d1t d2t d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => none)
    d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun _ _ _ _ _ => none)
    (fun t a =>
      Option.casesOn (specSimArg env nv a.1) none fun condVal =>
        let chosen? := specSimArg env nv (if condVal then a.2.1 else a.2.2.1)
        some (condVal, specSimPush env nv t chosen?))
    (fun _ _ _ _ => none) dExt dExt dExt (fun _ _ => none)
    dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
    d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t
    op.args

/-- Bounded head simulator checking whether setting parameter `p` to `c` resolves at least one
`.jnz` branch or `.select` condition, tracking surviving node count and resolved branch outcomes. -/
def simSpecDetail {rs : List Ty} (fuel : Nat) (nv : Nat) (env : SpecSimEnv)
    (tf : TFlat rs) : SimOutcome :=
  TFlat.casesOn (motive_1 := fun _ => SimOutcome) tf
    (fun {dts} op k =>
      Nat.casesOn fuel ⟨false, false, 1 + specFlatSize k, []⟩ fun fuel' =>
        Option.casesOn (simSelectCond? env nv op)
          (Option.casesOn (specSimLetStep env nv op.code op.args)
            (let sub := simSpecDetail fuel' (nv + dts.length) (specSimPushNones env nv dts) k
             ⟨sub.resJnz, sub.resSel, 1 + sub.survSz, sub.condPath⟩)
            fun res => simSpecDetail fuel' (nv + dts.length) (specSimPushVals env nv res) k)
          fun r =>
            let sub := simSpecDetail fuel' (nv + 1) r.2 k
            ⟨sub.resJnz, true, sub.survSz, r.1 :: sub.condPath⟩)
    (fun _ k =>
      Nat.casesOn fuel ⟨false, false, 1 + specFlatSize k, []⟩ fun fuel' =>
        let sub := simSpecDetail fuel' (nv + 1) (specSimPushNones env nv [i64]) k
        ⟨sub.resJnz, sub.resSel, 1 + sub.survSz, sub.condPath⟩)
    (fun _ k =>
      Nat.casesOn fuel ⟨false, false, 1 + specFlatSize k, []⟩ fun fuel' =>
        let sub := simSpecDetail fuel' (nv + 1) (specSimPushNones env nv [i64]) k
        ⟨sub.resJnz, sub.resSel, 1 + sub.survSz, sub.condPath⟩)
    (fun t _ k =>
      Nat.casesOn fuel ⟨false, false, 1 + specFlatSize k, []⟩ fun fuel' =>
        let sub := simSpecDetail fuel' (nv + 1) (specSimPushNones env nv [t]) k
        ⟨sub.resJnz, sub.resSel, 1 + sub.survSz, sub.condPath⟩)
    (fun _ _ k =>
      Nat.casesOn fuel ⟨false, false, 1 + specFlatSize k, []⟩ fun fuel' =>
        let sub := simSpecDetail fuel' nv env k
        ⟨sub.resJnz, sub.resSel, 1 + sub.survSz, sub.condPath⟩)
    (fun _ _ dts _ k _ =>
      Nat.casesOn fuel ⟨false, false, 1 + specFlatSize k, []⟩ fun fuel' =>
        let sub := simSpecDetail fuel' (nv + dts.length) (specSimPushNones env nv dts) k
        ⟨sub.resJnz, sub.resSel, 1 + sub.survSz, sub.condPath⟩)
    (fun tbl _ bs idx args k => ⟨false, false, specFlatSize (.callTable tbl bs idx args k), []⟩)
    (fun fn _ bs args k => ⟨false, false, specFlatSize (.callInd fn bs args k), []⟩)
    (fun sz al ts b k => ⟨false, false, specFlatSize (.stackalloc sz al ts b k), []⟩)
    (fun c t e =>
      Nat.casesOn fuel ⟨false, false, 1 + specFlatSize t + specFlatSize e, []⟩ fun fuel' =>
        Option.casesOn (specSimArg env nv c)
          (let st := simSpecDetail fuel' nv env t
           let se := simSpecDetail fuel' nv env e
           ⟨st.resJnz || se.resJnz, st.resSel || se.resSel, 1 + st.survSz + se.survSz,
             st.condPath ++ se.condPath⟩)
          fun bv => Bool.casesOn bv
            (let sub := simSpecDetail fuel' nv env e
             ⟨true, sub.resSel, sub.survSz, false :: sub.condPath⟩)
            (let sub := simSpecDetail fuel' nv env t
             ⟨true, sub.resSel, sub.survSz, true :: sub.condPath⟩))
    (fun _ _ => ⟨false, false, 1, []⟩) (fun _ => ⟨false, false, 1, []⟩)
    (fun _ _ _ => ⟨false, false, 1, []⟩) ⟨false, false, 1, []⟩
    (fun bs k => ⟨false, false, 1 + specBlocksSize bs + specFlatSize k, []⟩)
termination_by structural tf

/-- Estimate post-`Fold` surviving size when block `b` (`ts`, `bSize`) is duplicated into a
`selectConst (v1, v2)` caller at parameter `p : u` (discounting asymmetric `≤ 2`-node exit arms
whose address-arithmetic `TFlat` trees fold into indexed machine loads/stores). -/
def selPairSurvSz? {rs : List Ty} (ts : List Ty) (b : TFlat rs) (bSize p : Nat) (u : Ty)
    (v1 v2 : Val u) : Option Nat :=
  let o1 := simSpecDetail 20 ts.length (initSpecSimEnv p u v1 0 ts) b
  let o2 := simSpecDetail 20 ts.length (initSpecSimEnv p u v2 0 ts) b
  if (o1.resJnz || o1.resSel) && (o2.resJnz || o2.resSel) then
    if o1.condPath == o2.condPath && !o1.condPath.isEmpty then
      some (max o1.survSz o2.survSz)
    else if min o1.survSz o2.survSz ≤ 2 && o1.resJnz && o2.resJnz then
      some ((bSize + 1) / 4)
    else
      some (bSize - 1)
  else none

mutual
/-- Scan `tf` for `(hasCall, hasMem, termsOk)` under `cfg`. -/
def scanSelJoinFlags (cfg : TailDupConfig) {rs : List Ty} (tf : TFlat rs) : Bool × Bool × Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool × Bool × Bool) tf
    (fun _ k => scanSelJoinFlags cfg k) (fun _ k => scanSelJoinFlags cfg k)
    (fun _ k => scanSelJoinFlags cfg k)
    (fun _ _ k => let (hc, _, hok) := scanSelJoinFlags cfg k; (hc, true, hok))
    (fun _ _ k => let (hc, _, hok) := scanSelJoinFlags cfg k; (hc, true, hok))
    (fun _ _ _ _ k _ => let (_, hm, hok) := scanSelJoinFlags cfg k; (true, hm, hok))
    (fun _ _ _ _ _ k => let (_, hm, hok) := scanSelJoinFlags cfg k; (true, hm, hok))
    (fun _ _ _ _ k => let (_, hm, hok) := scanSelJoinFlags cfg k; (true, hm, hok))
    (fun _ _ _ _ _ => (true, true, false))
    (fun _ t e =>
      let (hc1, hm1, hok1) := scanSelJoinFlags cfg t
      let (hc2, hm2, hok2) := scanSelJoinFlags cfg e
      (hc1 || hc2, hm1 || hm2, hok1 && hok2))
    (fun _ _ => (false, false, true)) (fun _ => (false, false, cfg.allowRet))
    (fun _ _ _ => (false, false, cfg.allowExit)) (false, false, cfg.allowExit)
    (fun bs k =>
      let (hc1, hm1, hok1) := scanSelJoinFlagsB cfg bs
      let (hc2, hm2, hok2) := scanSelJoinFlags cfg k
      (hc1 || hc2, hm1 || hm2, hok1 && hok2))
termination_by structural tf

/-- Block-list companion of `scanSelJoinFlags`. -/
def scanSelJoinFlagsB (cfg : TailDupConfig) {rs : List Ty} {s : List (List Ty)}
    (bs : TBlocks rs s) : Bool × Bool × Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool × Bool × Bool) bs (false, false, true)
    fun b rest =>
      let (hc1, hm1, hok1) := scanSelJoinFlags cfg b
      let (hc2, hm2, hok2) := scanSelJoinFlagsB cfg rest
      (hc1 || hc2, hm1 || hm2, hok1 && hok2)
termination_by structural bs
end

/-- Check whether block `b` (`ts`) with incoming `calls` qualifies as a multi-arm `selectConst`
(`cneg`/`csel`) compare-join candidate; returns `some calls.length` when all incoming edges resolve
a constant-compared parameter within post-`Fold` size bounds (deferring to `constSpec` when `≥ 2`
edges share an identical immediate constant). -/
def selCmpJoinReqPreds? (cfg : TailDupConfig) {rs : List Ty} (ts : List Ty) (b : TFlat rs)
    (calls : List (List ArgValOpt)) : Option Nat :=
  let total := calls.length
  if !cfg.allowSelCmpJoin || total == 0 || total > 6 then none
  else if !calls.any (fun c => c.any ArgValOpt.isSelConst) then none
  else
    let (hasC, hasM, termsOk) := scanSelJoinFlags cfg b
    if (!cfg.allowCall && hasC) || (!cfg.allowMem && hasM) || !termsOk then none
    else
      let bSize := specFlatSize b
      if bSize > 128 then none
      else
        let rec tryParam (p : Nat) (us : List Ty) : Bool :=
          List.casesOn us false fun u rest =>
            let okHere :=
              if !isSpecTy u then false
              else
                let rec evalCalls (cs : List (List ArgValOpt))
                    (immSeen : List (Val u)) (selCnt survAcc : Nat) : Bool :=
                  List.casesOn cs (selCnt > 0 && survAcc ≤ 54 && survAcc ≤ bSize + 40) fun c cs' =>
                    ArgValOpt.casesOn ((c.drop p).headD .dyn) false
                      (fun t' v =>
                        Option.casesOn (castTy t' u v) false fun vu =>
                          if cfg.constSpec && immSeen.any (· == vu) then false
                          else
                            let o := simSpecDetail 20 ts.length (initSpecSimEnv p u vu 0 ts) b
                            if o.resJnz || o.resSel then
                              evalCalls cs' (vu :: immSeen) selCnt (survAcc + o.survSz)
                            else false)
                      (fun t' v1 v2 =>
                        Option.casesOn (castTy t' u v1) false fun u1 =>
                          Option.casesOn (castTy t' u v2) false fun u2 =>
                            Option.casesOn (selPairSurvSz? ts b bSize p u u1 u2) false fun sz =>
                              evalCalls cs' immSeen (selCnt + 1) (survAcc + sz))
                evalCalls calls [] 0 0
            if okHere then true else tryParam (p + 1) rest
        if tryParam 0 ts then some total else none

/-- True iff `bi` at `lvl` matches a pre-checked `selCmpJoinReqPreds?` count and is acyclic. -/
def isSelCmpJoinCandidate (lvl : Nat) (totalJumps : JumpMap) (bi : PlanInfo)
    (selCand : Option Nat) : Bool :=
  Option.casesOn selCand false fun reqPreds =>
    totalJumps.get lvl == reqPreds && bi.jumps.get lvl == 0

/-- Per-block extra tail-dup candidate info: `(latchCand, selCmpJoinReqPreds?)`. -/
abbrev ExtraDupCand := Option (Nat × Bool) × Option Nat

/-- Check if block `bi` at `lvl` is an eligible tiny non-self-recursive tail-dup candidate. -/
def isDupCandidate (cfg : TailDupConfig) (lvl : Nat) (totalJumps : JumpMap)
    (bi : PlanInfo) : Bool :=
  let preds := totalJumps.get lvl
  1 ≤ preds && preds ≤ cfg.maxPreds &&
    bi.jumps.get lvl == 0 &&
    Option.casesOn bi.tailInstrs? false fun n => n ≤ cfg.maxInstrs

/-- True when a `.jnz` arm is a single trivial terminator allowed by `cfg`. -/
def trivJnzTermOk (cfg : TailDupConfig) {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ => true) (fun _ => cfg.allowRet) (fun _ _ _ => cfg.allowExit)
    cfg.allowExit (fun _ _ => false)

/-- Inspect whether `b` is a straight-line prefix followed by `.jnz _ t e` whose arms are both
trivial terminators allowed by `cfg`, returning `(instrCount, hasMem)`. -/
def trivJnzInfo? (cfg : TailDupConfig) {rs : List Ty} (tf : TFlat rs) (n : Nat) (m : Bool) :
    Option (Nat × Bool) :=
  TFlat.casesOn (motive_1 := fun _ => Option (Nat × Bool)) tf
    (fun _ k => trivJnzInfo? cfg k (n + 1) m)
    (fun _ _ => none) (fun _ _ => none)
    (fun _ _ k => trivJnzInfo? cfg k (n + 1) true)
    (fun _ _ k => trivJnzInfo? cfg k (n + 1) true)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun _ t e => if trivJnzTermOk cfg t && trivJnzTermOk cfg e then some (n, m) else none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Check whether block `bi` at `lvl` in `[nl, nl + len)` qualifies as a tiny `.jnz`
loop-latch candidate under `cfg` (targeting an enclosing loop header `< nl`, or a sibling
back-edge header `s < lvl` when the latch exits directly via `.ret`/`.exit`/`.hlt` with no
second `.jump`). -/
def isJnzLatchCandidate (cfg : TailDupConfig) (nl len : Nat) (adj : List (Nat × List Nat))
    (entryJumps : JumpMap) (lvl : Nat) (totalJumps totalBareJnz : JumpMap) (loopHdrs : List Nat)
    (bi : PlanInfo) (cand : Option (Nat × Bool)) : Bool :=
  if !cfg.allowJnzLatch then false
  else
    Option.casesOn cand false fun im =>
      let (ins, hasM) := im
      let preds := totalJumps.get lvl
      if !(ins ≤ cfg.maxLatchInstrs && 1 ≤ preds && preds ≤ cfg.maxLatchPreds &&
          (cfg.allowMem || !hasM) && bi.jumps.get lvl == 0 &&
          (preds == 1 || cfg.allowBareJnzLatch || totalBareJnz.get lvl == 0)) then false
      else if !cfg.requireLoopHdr then true
      else
        let outerSuccs := collectLocal 0 nl bi.jumps
        if outerSuccs.any (fun s => loopHdrs.contains s) then true
        else if entryJumps.get lvl > 0 then false
        else
          let localSuccs := collectLocal nl len bi.jumps
          bi.jumps.card == 1 && localSuccs.any fun s =>
            s < lvl && (reachFixpoint forwardReachStep adj (len + 1) [s]).contains lvl

/-- Variant of `chooseActs` allowing cycle breaking when `defer` would stall a
2-block mutual cycle: only defer to `t > lvl` when `t` does not jump back to `lvl`. -/
def hasAcyclicHigherEligible (cfg : TailDupConfig) (nl len lvl : Nat)
    (adj : List (Nat × List Nat)) (entryJumps totalJumps totalBareJnz : JumpMap)
    (loopHdrs : List Nat) (reach : List Nat) (bis : List PlanInfo) (cands : List ExtraDupCand)
    (localSuccs : List Nat) : Bool :=
  let rec checkIdx (idx : Nat) (bs : List PlanInfo) (lcs : List ExtraDupCand) : Bool :=
    List.casesOn bs false fun b rest =>
      let t := nl + idx
      let (lc, sc) := lcs.headD (none, none)
      let elig := isDupCandidate cfg t totalJumps b ||
        isJnzLatchCandidate cfg nl len adj entryJumps t totalJumps totalBareJnz loopHdrs b lc ||
        isSelCmpJoinCandidate t totalJumps b sc
      if t > lvl && localSuccs.contains t && (!cfg.dropDead || reach.contains t) &&
          elig && b.jumps.get lvl == 0 then true
      else checkIdx (idx + 1) rest (lcs.drop 1)
  checkIdx 0 bis cands

/-- Select `DupAct` for each block in a `.group`, guaranteeing no `.dup` block targets `.dup` or
`.drop` in the same `.group` (including `.jnz` loop latches and `selectConst` compare joins). -/
def chooseActs (cfg : TailDupConfig) (nl len : Nat) (adj : List (Nat × List Nat))
    (entryJumps : JumpMap) (reach : List Nat) (totalJumps totalBareJnz : JumpMap)
    (loopHdrs : List Nat) (allBis : List PlanInfo) (allCands : List ExtraDupCand)
    (idx : Nat) (bis : List PlanInfo) (lcRest : List ExtraDupCand)
    (dupSet dupTargets : List Nat) : List DupAct :=
  List.casesOn bis [] fun bi rest =>
    let lvl := nl + idx
    if cfg.dropDead && !reach.contains lvl then
      .drop :: chooseActs cfg nl len adj entryJumps reach totalJumps totalBareJnz loopHdrs allBis
        allCands (idx + 1) rest (lcRest.drop 1) dupSet dupTargets
    else
      let localSuccs := collectLocal nl len bi.jumps
      let (lc, sc) := lcRest.headD (none, none)
      let cand := isDupCandidate cfg lvl totalJumps bi ||
        isJnzLatchCandidate cfg nl len adj entryJumps lvl totalJumps totalBareJnz loopHdrs bi lc ||
        isSelCmpJoinCandidate lvl totalJumps bi sc
      let conflict := dupTargets.contains lvl || localSuccs.any (fun t => dupSet.contains t)
      let defer := hasAcyclicHigherEligible cfg nl len lvl adj entryJumps totalJumps totalBareJnz
        loopHdrs reach allBis allCands localSuccs
      if cand && !conflict && !defer then
        .dup :: chooseActs cfg nl len adj entryJumps reach totalJumps totalBareJnz loopHdrs allBis
          allCands (idx + 1) rest (lcRest.drop 1) (lvl :: dupSet) (localSuccs ++ dupTargets)
      else
        .keep :: chooseActs cfg nl len adj entryJumps reach totalJumps totalBareJnz loopHdrs allBis
          allCands (idx + 1) rest (lcRest.drop 1) dupSet dupTargets
termination_by structural bis

/-- Merge outer jumps, bare `.jnz` jumps, and `changed` flag across `acts` and `bis`, scaling
`.dup` blocks' outer jumps by their incoming predecessor count `totalJumps.get (nl + idx)`. -/
def mergeGroupInfo (nl len : Nat) (totalJumps : JumpMap)
    (idx : Nat) (acts : List DupAct) (bis : List PlanInfo)
    (jAcc bAcc : JumpMap) (cAcc : Bool) : JumpMap × JumpMap × Bool :=
  List.casesOn acts (jAcc, bAcc, cAcc) fun a acts' =>
    List.casesOn bis (jAcc, bAcc, cAcc) fun bi bis' =>
      DupAct.casesOn a
        (mergeGroupInfo nl len totalJumps (idx + 1) acts' bis'
          (jAcc.merge (bi.jumps.eraseRange nl len))
          (bAcc.merge (bi.bareJnzJumps.eraseRange nl len)) (cAcc || bi.changed))
        (let preds := totalJumps.get (nl + idx)
         mergeGroupInfo nl len totalJumps (idx + 1) acts' bis'
           (jAcc.addScaled (bi.jumps.eraseRange nl len) preds)
           (bAcc.merge (bi.bareJnzJumps.eraseRange nl len)) true)
        (mergeGroupInfo nl len totalJumps (idx + 1) acts' bis' jAcc bAcc true)
termination_by structural acts

/-- Decide the `.group` plan and post-duplication `PlanInfo`. -/
def decideGroup (cfg : TailDupConfig) (nl : Nat) (loopHdrs : List Nat)
    (sig : List (List Ty)) (pbs : DupPlanB) (bis : List PlanInfo)
    (cands : List ExtraDupCand) (pk : DupPlan) (ik : PlanInfo) :
    DupPlan × PlanInfo :=
  let len := sig.length
  if len == 0 then
    (.group [] pbs pk, ⟨ik.jumps, ik.bareJnzJumps, ik.tailInstrs?, true⟩)
  else
    let init := collectLocal nl len ik.jumps
    let adj := buildAdj nl len nl bis
    let reach :=
      if cfg.dropDead then reachFixpoint forwardReachStep adj (len + 1) init else []
    let totalJumps := mergeReachJumps nl cfg.dropDead reach 0 bis ik.jumps
    let totalBareJnz := mergeReachBareJumps nl cfg.dropDead reach 0 bis ik.bareJnzJumps
    let acts := chooseActs cfg nl len adj ik.jumps reach totalJumps totalBareJnz loopHdrs bis
      cands 0 bis cands [] []
    let (jumps, bareJnz, changed) :=
      mergeGroupInfo nl len totalJumps 0 acts bis (ik.jumps.eraseRange nl len)
        (ik.bareJnzJumps.eraseRange nl len) ik.changed
    (.group acts pbs pk, ⟨jumps, bareJnz, none, changed⟩)

/-- Extend `loopHdrs` with any cyclic loop-header block `[nl, nl + bis.length)` from `bis`
(either direct self-loop `bi.jumps.get lvl > 0` or multi-block cycle in `adj`). -/
def collectSelfLoopHdrs (nl : Nat) (loopHdrs : List Nat) (bis : List PlanInfo) : List Nat :=
  let len := bis.length
  let adj := buildAdj nl len nl bis
  let rec go (idx : Nat) (acc : List Nat) (xs : List PlanInfo) : List Nat :=
    List.casesOn xs acc fun bi rest =>
      let lvl := nl + idx
      let inCycle := bi.jumps.get lvl > 0 ||
        let succs := collectLocal nl len bi.jumps
        !succs.isEmpty && (reachFixpoint forwardReachStep adj (len + 1) succs).contains lvl
      let acc' := if inCycle then lvl :: acc else acc
      go (idx + 1) acc' rest
  go 0 loopHdrs bis

/-- Child `SpecStatTree` projection helpers for `buildPlanWithHdrs`. -/
def SpecStatTree.sub1 (s : SpecStatTree) : SpecStatTree :=
  SpecStatTree.casesOn (motive_1 := fun _ => SpecStatTree) s .empty id
    (fun _ _ => .empty) (fun _ _ _ => .empty)

def SpecStatTree.subT (s : SpecStatTree) : SpecStatTree :=
  SpecStatTree.casesOn (motive_1 := fun _ => SpecStatTree) s .empty (fun _ => .empty)
    (fun t _ => t) (fun _ _ _ => .empty)

def SpecStatTree.subE (s : SpecStatTree) : SpecStatTree :=
  SpecStatTree.casesOn (motive_1 := fun _ => SpecStatTree) s .empty (fun _ => .empty)
    (fun _ e => e) (fun _ _ _ => .empty)

def SpecStatTree.grpParts (s : SpecStatTree) :
    List (List (List ArgValOpt)) × SpecStatTreeB × SpecStatTree :=
  SpecStatTree.casesOn
    (motive_1 := fun _ => List (List (List ArgValOpt)) × SpecStatTreeB × SpecStatTree)
    s ([], .nil, .empty) (fun _ => ([], .nil, .empty)) (fun _ _ => ([], .nil, .empty))
    fun cs bs k => (cs, bs, k)

def SpecStatTreeB.hd (s : SpecStatTreeB) : SpecStatTree :=
  SpecStatTreeB.casesOn (motive_2 := fun _ => SpecStatTree) s .empty fun b _ => b

def SpecStatTreeB.tl (s : SpecStatTreeB) : SpecStatTreeB :=
  SpecStatTreeB.casesOn (motive_2 := fun _ => SpecStatTreeB) s .nil fun _ bs => bs

mutual
/-- Pass-1 planner tracking enclosing self-loop headers `loopHdrs`, scoped `SpecStatTree`,
and label depth `nl`. -/
def buildPlanWithHdrs (cfg : TailDupConfig) (stats : SpecStatTree) {rs : List Ty}
    (loopHdrs : List Nat) (nl : Nat) (tf : TFlat rs) : DupPlan × PlanInfo :=
  TFlat.casesOn (motive_1 := fun _ => DupPlan × PlanInfo) tf
    (fun _ k =>
      let (pk, ik) := buildPlanWithHdrs cfg stats.sub1 loopHdrs nl k
      (.node1 pk, ⟨ik.jumps, ik.bareJnzJumps, ik.tailInstrs?.map (· + 1), ik.changed⟩))
    (fun _ k =>
      let (pk, ik) := buildPlanWithHdrs cfg stats.sub1 loopHdrs nl k
      (.node1 pk, ⟨ik.jumps, ik.bareJnzJumps, ik.tailInstrs?.map (· + 1), ik.changed⟩))
    (fun _ k =>
      let (pk, ik) := buildPlanWithHdrs cfg stats.sub1 loopHdrs nl k
      (.node1 pk, ⟨ik.jumps, ik.bareJnzJumps, ik.tailInstrs?.map (· + 1), ik.changed⟩))
    (fun _ _ k =>
      let (pk, ik) := buildPlanWithHdrs cfg stats.sub1 loopHdrs nl k
      let ti := if cfg.allowMem then ik.tailInstrs?.map (· + 1) else none
      (.node1 pk, ⟨ik.jumps, ik.bareJnzJumps, ti, ik.changed⟩))
    (fun _ _ k =>
      let (pk, ik) := buildPlanWithHdrs cfg stats.sub1 loopHdrs nl k
      let ti := if cfg.allowMem then ik.tailInstrs?.map (· + 1) else none
      (.node1 pk, ⟨ik.jumps, ik.bareJnzJumps, ti, ik.changed⟩))
    (fun _ _ _ _ k _ =>
      let (pk, ik) := buildPlanWithHdrs cfg stats.sub1 loopHdrs nl k
      let ti := if cfg.allowCall then ik.tailInstrs?.map (· + 1) else none
      (.node1 pk, ⟨ik.jumps, ik.bareJnzJumps, ti, ik.changed⟩))
    (fun _ _ _ _ _ k =>
      let (pk, ik) := buildPlanWithHdrs cfg stats.sub1 loopHdrs nl k
      let ti := if cfg.allowCall then ik.tailInstrs?.map (· + 1) else none
      (.node1 pk, ⟨ik.jumps, ik.bareJnzJumps, ti, ik.changed⟩))
    (fun _ _ _ _ k =>
      let (pk, ik) := buildPlanWithHdrs cfg stats.sub1 loopHdrs nl k
      let ti := if cfg.allowCall then ik.tailInstrs?.map (· + 1) else none
      (.node1 pk, ⟨ik.jumps, ik.bareJnzJumps, ti, ik.changed⟩))
    (fun _ _ _ body k =>
      let (pb, ib) := buildPlanWithHdrs cfg stats.subT [] 1 body
      let (pk, ik) := buildPlanWithHdrs cfg stats.subE loopHdrs nl k
      (.node2 pb pk, ⟨ik.jumps, ik.bareJnzJumps, none, ib.changed || ik.changed⟩))
    (fun _ t e =>
      let (pt, it) := buildPlanWithHdrs cfg stats.subT loopHdrs nl t
      let (pe, ie) := buildPlanWithHdrs cfg stats.subE loopHdrs nl e
      let bare := (it.bareJnzJumps.merge ie.bareJnzJumps).merge
        ((bareJumpOf nl t).merge (bareJumpOf nl e))
      (.node2 pt pe, ⟨it.jumps.merge ie.jumps, bare, none, it.changed || ie.changed⟩))
    (fun j _ =>
      if j < nl then (.leaf, ⟨JumpMap.singleton (nl - 1 - j), .empty, some 0, false⟩)
      else (.leaf, ⟨.empty, .empty, some 0, false⟩))
    (fun _ => (.leaf, ⟨.empty, .empty, if cfg.allowRet then some 0 else none, false⟩))
    (fun _ _ _ => (.leaf, ⟨.empty, .empty, if cfg.allowExit then some 0 else none, false⟩))
    (.leaf, ⟨.empty, .empty, if cfg.allowExit then some 0 else none, false⟩)
    (fun {sig} bodies k =>
      let nl' := nl + sig.length
      let (gCalls, sbs, sk) := stats.grpParts
      let innerHdrs :=
        if cfg.allowJnzLatch then
          let rawCfg := { cfg with allowJnzLatch := false, allowSelCmpJoin := false }
          let (_, rawBis, _) := buildPlanWithHdrsB rawCfg .nil [] loopHdrs nl' bodies
          collectSelfLoopHdrs nl loopHdrs rawBis
        else loopHdrs
      let (pbs, bis, cands) := buildPlanWithHdrsB cfg sbs gCalls innerHdrs nl' bodies
      let (pk, ik) := buildPlanWithHdrs cfg sk innerHdrs nl' k
      decideGroup cfg nl loopHdrs sig pbs bis cands pk ik)
termination_by structural tf

/-- Block-list companion of `buildPlanWithHdrs`. -/
def buildPlanWithHdrsB (cfg : TailDupConfig) (sbs : SpecStatTreeB)
    (gCalls : List (List (List ArgValOpt))) {rs : List Ty}
    (loopHdrs : List Nat) (nl : Nat) {sig : List (List Ty)}
    (bs : TBlocks rs sig) : DupPlanB × List PlanInfo × List ExtraDupCand :=
  TBlocks.casesOn (motive_2 := fun _ _ => DupPlanB × List PlanInfo × List ExtraDupCand) bs
    (.nil, [], []) fun {ts} {_} b rest =>
      let (pb, ib) := buildPlanWithHdrs cfg sbs.hd loopHdrs nl b
      let (pbs, bis, lcs) := buildPlanWithHdrsB cfg sbs.tl (gCalls.drop 1) loopHdrs nl rest
      let lc := if cfg.allowJnzLatch then trivJnzInfo? cfg b 0 false else none
      let sc :=
        if cfg.allowSelCmpJoin then selCmpJoinReqPreds? cfg ts b (gCalls.headD []) else none
      (.cons pb pbs, ib :: bis, (lc, sc) :: lcs)
termination_by structural bs
end

/-- Single-pass bottom-up planner over `TFlat rs` tracking enclosing label depth `nl`. -/
def buildPlan (cfg : TailDupConfig) {rs : List Ty} (nl : Nat) (tf : TFlat rs) :
    DupPlan × PlanInfo :=
  let stats := if cfg.allowSelCmpJoin then collectSpecStats nl .empty tf else .empty
  buildPlanWithHdrs cfg stats [] nl tf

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
  List.casesOn sig [] fun ts sig' =>
    List.casesOn acts [] fun a acts' =>
      DupAct.casesOn a (ts :: filterActsSig acts' sig') (filterActsSig acts' sig')
        (filterActsSig acts' sig')
termination_by structural sig

/-- Tuple of `false` (dead) boolean labels matching `sig`. -/
def allFalse (sig : List (List Ty)) : Tup BoolL sig :=
  List.casesOn (motive := fun s => Tup BoolL s) sig () fun _ sig' => (false, allFalse sig')
termination_by structural sig

/-- Label-liveness tuple for validating `.dup` blocks (`true` iff `.keep`). -/
def noDupBoolTup (acts : List DupAct) (sig : List (List Ty)) : Tup BoolL sig :=
  List.casesOn (motive := fun s => Tup BoolL s) sig () fun _ sig' =>
    List.casesOn acts (false, allFalse sig') fun a acts' =>
      DupAct.casesOn a (true, noDupBoolTup acts' sig') (false, noDupBoolTup acts' sig')
        (false, noDupBoolTup acts' sig')
termination_by structural sig

/-- Label-liveness tuple for validating `.keep` blocks and entry `k` (`true` iff `.keep` or
`.dup`). -/
def dupBoolTup (acts : List DupAct) (sig : List (List Ty)) : Tup BoolL sig :=
  List.casesOn (motive := fun s => Tup BoolL s) sig () fun _ sig' =>
    List.casesOn acts (false, allFalse sig') fun a acts' =>
      DupAct.casesOn a (true, dupBoolTup acts' sig') (true, dupBoolTup acts' sig')
        (false, dupBoolTup acts' sig')
termination_by structural sig

/-- Tuple of `.dead` labels matching `sig`. -/
def deadTup {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sig : List (List Ty)) : Tup (DupL V L rs) sig :=
  List.casesOn (motive := fun s => Tup (DupL V L rs) s) sig () fun _ sig' => (.dead, deadTup sig')
termination_by structural sig

/-- Expand kept output labels `Tup L (filterActsSig acts sig)` into `Tup (DupL V L rs) sig`
(marking `.dup` and `.drop` slots as `.dead`). -/
def expandKeepLabels {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List DupAct) (sig : List (List Ty)) :
    Tup L (filterActsSig acts sig) → Tup (DupL V L rs) sig :=
  List.casesOn
    (motive := fun s => Tup L (filterActsSig acts s) → Tup (DupL V L rs) s) sig
    (fun _ => ())
    fun ts sig' =>
      List.casesOn
        (motive := fun a => Tup L (filterActsSig a (ts :: sig')) → Tup (DupL V L rs) (ts :: sig'))
        acts
        (fun _ => (.dead, deadTup sig'))
        fun a acts' =>
          DupAct.casesOn
            (motive := fun x =>
              Tup L (filterActsSig (x :: acts') (ts :: sig')) → Tup (DupL V L rs) (ts :: sig')) a
            (fun xs => (.keep xs.1, expandKeepLabels acts' sig' xs.2))
            (fun js => (.dead, expandKeepLabels acts' sig' js))
            (fun js => (.dead, expandKeepLabels acts' sig' js))
termination_by structural sig

mutual
/-- Single-pass `O(N)` validator checking plan structure and verifying no reachable `.jump`
targets a dropped (`.dead`) label. -/
def validatePlan {rs : List Ty} (plan : DupPlan) (e : Expr UnitV BoolL rs) : Bool :=
  DupPlan.casesOn (motive_1 := fun _ => Bool) plan
    (Expr.casesOn (motive_1 := fun _ => Bool) e
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
      (fun ok _ => ok) (fun _ => true) (fun _ _ _ => true) true (fun _ _ => false))
    (fun pk =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun {ts} _ k => validatePlan pk (k (Tup.units ts)))
        (fun _ k => validatePlan pk (k ()))
        (fun _ k => validatePlan pk (k ()))
        (fun _ _ k => validatePlan pk (k ()))
        (fun _ _ k => validatePlan pk k)
        (fun _ _ bs _ k _ => validatePlan pk (k (Tup.units bs)))
        (fun _ _ bs _ _ k => validatePlan pk (k (Tup.units bs)))
        (fun _ _ bs _ k => validatePlan pk (k (Tup.units bs)))
        (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ => false)
        (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false))
    (fun pt pe =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
        (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
        (fun _ _ _ _ _ => false)
        (fun _ _ {ts} body k =>
          validatePlan pt (body () true) && validatePlan pe (k (Tup.units ts)))
        (fun _ t e' => validatePlan pt t && validatePlan pe e')
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false))
    (fun acts pbs pk =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
        (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
        (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
        (fun {sig} bodies k =>
          let lsNo := noDupBoolTup acts sig
          let lsYes := dupBoolTup acts sig
          validateDupBlocks acts pbs (bodies lsNo) &&
          validateKeptBlocks acts pbs (bodies lsYes) &&
          validatePlan pk (k lsYes)))
termination_by structural plan

/-- Validate every `.dup` block under `lsNo` (verifying exact `acts`/`pbs`/`sig` lengths). -/
def validateDupBlocks {rs : List Ty} (acts : List DupAct) (pbs : DupPlanB)
    {sig : List (List Ty)} (bs : Blocks UnitV BoolL rs sig) : Bool :=
  DupPlanB.casesOn (motive_2 := fun _ => Bool) pbs
    (Blocks.casesOn (motive_2 := fun _ _ => Bool) bs (List.casesOn acts true fun _ _ => false)
      fun _ _ => false)
    fun pb pbs' =>
      Blocks.casesOn (motive_2 := fun _ _ => Bool) bs false fun {ts} {_} b rest =>
        List.casesOn acts false fun a acts' =>
          DupAct.casesOn a
            (validateDupBlocks acts' pbs' rest)
            (validatePlan pb (b (Tup.units ts)) && validateDupBlocks acts' pbs' rest)
            (validateDupBlocks acts' pbs' rest)
termination_by structural pbs

/-- Validate every `.keep` block under `lsYes`. -/
def validateKeptBlocks {rs : List Ty} (acts : List DupAct) (pbs : DupPlanB)
    {sig : List (List Ty)} (bs : Blocks UnitV BoolL rs sig) : Bool :=
  DupPlanB.casesOn (motive_2 := fun _ => Bool) pbs
    (Blocks.casesOn (motive_2 := fun _ _ => Bool) bs (List.casesOn acts true fun _ _ => false)
      fun _ _ => false)
    fun pb pbs' =>
      Blocks.casesOn (motive_2 := fun _ _ => Bool) bs false fun {ts} {_} b rest =>
        List.casesOn acts false fun a acts' =>
          DupAct.casesOn a
            (validatePlan pb (b (Tup.units ts)) && validateKeptBlocks acts' pbs' rest)
            (validateKeptBlocks acts' pbs' rest)
            (validateKeptBlocks acts' pbs' rest)
termination_by structural pbs
end

mutual
/-- Single-pass verified PHOAS rewriter guided by `DupPlan`. -/
def rewriteExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (plan : DupPlan)
    (e : Expr (Arg V) (DupL V L rs) rs) : Expr V L rs :=
  Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
    (fun op k => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun pk => .let_ (flattenOp op) fun xs => rewriteExpr pk (k (toArgTup xs)))
      (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun pk => .roAddr sym fun v => rewriteExpr pk (k (.var v)))
      (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun pk => .fnAddr sym fun v => rewriteExpr pk (k (.var v)))
      (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun t a k => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun pk => .load t (flattenArg a) fun v => rewriteExpr pk (k (.var v)))
      (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun v a k => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun pk => .store (flattenArg v) (flattenArg a) (rewriteExpr pk k))
      (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun f _ _ args k h => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun pk => .call f (hint := h) (flattenArgs args) fun xs => rewriteExpr pk (k (toArgTup xs)))
      (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun tbl _ _ idx args k => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun pk =>
        .callTable tbl (flattenArg idx) (flattenArgs args) fun xs =>
          rewriteExpr pk (k (toArgTup xs)))
      (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun fn _ _ args k => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun pk =>
        .callInd (flattenArg fn) (flattenArgs args) fun xs => rewriteExpr pk (k (toArgTup xs)))
      (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun size align _ body k => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun _ => .hlt)
      (fun pb pk =>
        .stackalloc size align
          (fun p d => rewriteExpr pb (body (.var p) (.keep d)))
          (fun xs => rewriteExpr pk (k (toArgTup xs))))
      (fun _ _ _ => .hlt))
    (fun c t e' => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt (fun _ => .hlt)
      (fun pt pe => .jnz (flattenArg c) (rewriteExpr pt t) (rewriteExpr pe e'))
      (fun _ _ _ => .hlt))
    (fun j args => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan
      (DupL.casesOn (motive := fun _ => Expr V L rs) j
        (fun l => .jump l (flattenArgs args)) .hlt fun body => body (flattenArgs args))
      (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun vs => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan (.ret (flattenArgs vs))
      (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun f _ args => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan
      (.exit f (flattenArgs args)) (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    .hlt
    (fun {sig} bodies k => DupPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan .hlt
      (fun _ => .hlt) (fun _ _ => .hlt)
      fun acts pbs pk =>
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
          rewriteExpr pk (k lsDup))
termination_by structural e

/-- Build `Tup (DupL V L rs) sig` replacing `.dup` positions with `.dup` closures over `lsNo`. -/
def buildDupLabels {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List DupAct) (pbs : DupPlanB) {sig : List (List Ty)}
    (bs : Blocks (Arg V) (DupL V L rs) rs sig) :
    Tup (DupL V L rs) sig → Tup (DupL V L rs) sig :=
  Blocks.casesOn (motive_2 := fun s _ => Tup (DupL V L rs) s → Tup (DupL V L rs) s) bs
    (fun _ => ())
    fun {_} {sig'} b rest xs =>
      List.casesOn acts (.dead, deadTup sig') fun a acts' =>
        DupPlanB.casesOn (motive_2 := fun _ => Tup (DupL V L rs) (_ :: sig')) pbs
          (.dead, deadTup sig')
          fun pb pbs' =>
            DupAct.casesOn a
              (xs.1, buildDupLabels acts' pbs' rest xs.2)
              (.dup (fun args => rewriteExpr pb (b args)), buildDupLabels acts' pbs' rest xs.2)
              (.dead, buildDupLabels acts' pbs' rest xs.2)
termination_by structural bs

/-- Emit only blocks marked `.keep` in `acts`, building `Blocks V L rs (filterActsSig acts sig)`. -/
def rewriteKeptBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List DupAct) (pbs : DupPlanB) :
    {sig : List (List Ty)} → Blocks (Arg V) (DupL V L rs) rs sig →
    Blocks V L rs (filterActsSig acts sig)
  | [], .nil => .nil
  | ts :: sig', .cons b rest =>
    List.casesOn (motive := fun a => Blocks V L rs (filterActsSig a (ts :: sig'))) acts .nil
      fun a acts' =>
        DupPlanB.casesOn
          (motive_2 := fun _ => Blocks V L rs (filterActsSig (a :: acts') (ts :: sig'))) pbs
          (DupAct.casesOn
            (motive := fun x => Blocks V L rs (filterActsSig (x :: acts') (ts :: sig'))) a
            (.cons (fun _ => .hlt) (rewriteKeptBlocks acts' .nil rest))
            (rewriteKeptBlocks acts' .nil rest)
            (rewriteKeptBlocks acts' .nil rest))
          fun pb pbs' =>
            DupAct.casesOn
              (motive := fun x => Blocks V L rs (filterActsSig (x :: acts') (ts :: sig'))) a
              (.cons (fun xs => rewriteExpr pb (b (toArgTup xs)))
                (rewriteKeptBlocks acts' pbs' rest))
              (rewriteKeptBlocks acts' pbs' rest)
              (rewriteKeptBlocks acts' pbs' rest)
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
def SpecPlan.hasChanges (p : SpecPlan) : Bool :=
  SpecPlan.casesOn (motive_1 := fun _ => Bool) p false
    (fun k => k.hasChanges)
    (fun t e => t.hasChanges || e.hasChanges)
    (fun acts bs k =>
      acts.any (fun a => BlockSpecAct.casesOn a false fun _ _ _ _ => true) ||
      bs.hasChanges || k.hasChanges)
termination_by structural p

/-- Block-list companion of `SpecPlan.hasChanges`. -/
def SpecPlanB.hasChanges (bs : SpecPlanB) : Bool :=
  SpecPlanB.casesOn (motive_2 := fun _ => Bool) bs false fun b rest =>
    b.hasChanges || rest.hasChanges
termination_by structural bs
end

/-! ### Phase 1: Untrusted `O(N)` `TFlat` Constant-Arg Join Planner (`buildSpecPlan`) -/

/-- True iff argument `p` of `args` is an `.imm` constant. -/
def hasImmArgAt (p : Nat) {ts : List Ty} : Tup (Arg K) ts → Bool :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Bool) ts (fun _ => false) fun _ _ xs =>
    Nat.casesOn p (Arg.casesOn xs.1 (fun _ => false) fun _ => true) fun p' =>
      hasImmArgAt p' xs.2
termination_by structural ts

mutual
/-- Count self-recursive jumps inside `tf` targeting `selfIdx` (`immCount, totalSelf`). -/
def countSelfImmJumps {rs : List Ty} (selfIdx p : Nat) (tf : TFlat rs) : Nat × Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat × Nat) tf
    (fun _ k => countSelfImmJumps selfIdx p k) (fun _ k => countSelfImmJumps selfIdx p k)
    (fun _ k => countSelfImmJumps selfIdx p k) (fun _ _ k => countSelfImmJumps selfIdx p k)
    (fun _ _ k => countSelfImmJumps selfIdx p k) (fun _ _ _ _ k _ => countSelfImmJumps selfIdx p k)
    (fun _ _ _ _ _ k => countSelfImmJumps selfIdx p k)
    (fun _ _ _ _ k => countSelfImmJumps selfIdx p k)
    (fun _ _ _ _ k => countSelfImmJumps selfIdx p k)
    (fun _ t e =>
      let (a1, b1) := countSelfImmJumps selfIdx p t
      let (a2, b2) := countSelfImmJumps selfIdx p e
      (a1 + a2, b1 + b2))
    (fun j args =>
      if j == selfIdx then if hasImmArgAt p args then (1, 1) else (0, 1) else (0, 0))
    (fun _ => (0, 0)) (fun _ _ _ => (0, 0)) (0, 0)
    (fun {sig} bs k =>
      let (a1, b1) := countSelfImmJumpsB (selfIdx + sig.length) p bs
      let (a2, b2) := countSelfImmJumps (selfIdx + sig.length) p k
      (a1 + a2, b1 + b2))
termination_by structural tf

/-- Block-list companion of `countSelfImmJumps`. -/
def countSelfImmJumpsB {rs : List Ty} (selfIdx p : Nat) {s : List (List Ty)}
    (bs : TBlocks rs s) : Nat × Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat × Nat) bs (0, 0) fun b rest =>
    let (a1, b1) := countSelfImmJumps selfIdx p b
    let (a2, b2) := countSelfImmJumpsB selfIdx p rest
    (a1 + a2, b1 + b2)
termination_by structural bs
end

mutual
/-- True iff `tf` contains a jump targeting `targetIdx`. -/
def specJumpsTo {rs : List Ty} (targetIdx : Nat) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ k => specJumpsTo targetIdx k) (fun _ k => specJumpsTo targetIdx k)
    (fun _ k => specJumpsTo targetIdx k) (fun _ _ k => specJumpsTo targetIdx k)
    (fun _ _ k => specJumpsTo targetIdx k) (fun _ _ _ _ k _ => specJumpsTo targetIdx k)
    (fun _ _ _ _ _ k => specJumpsTo targetIdx k) (fun _ _ _ _ k => specJumpsTo targetIdx k)
    (fun _ _ _ _ k => specJumpsTo targetIdx k)
    (fun _ t e => specJumpsTo targetIdx t || specJumpsTo targetIdx e)
    (fun j _ => j == targetIdx) (fun _ => false) (fun _ _ _ => false) false
    (fun {sig} bs k =>
      specJumpsToB (targetIdx + sig.length) bs || specJumpsTo (targetIdx + sig.length) k)
termination_by structural tf

/-- Block-list companion of `specJumpsTo`. -/
def specJumpsToB {rs : List Ty} (targetIdx : Nat) {s : List (List Ty)} (bs : TBlocks rs s) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) bs false fun b rest =>
    specJumpsTo targetIdx b || specJumpsToB targetIdx rest
termination_by structural bs
end

/-- Insert or increment `(v, 1)` in an association list `(Val u × Nat)`. -/
def addValCount {u : Ty} (v : Val u) (xs : List (Val u × Nat)) : List (Val u × Nat) :=
  List.casesOn xs [(v, 1)] fun wc rest =>
    if wc.1 == v then (wc.1, wc.2 + 1) :: rest else wc :: addValCount v rest
termination_by structural xs

/-- Insert `(v, cnt, survSz)` descending by `cnt` into a small sorted list. -/
def insertDescCount {u : Ty} (e : Val u × Nat × Nat)
    (xs : List (Val u × Nat × Nat)) : List (Val u × Nat × Nat) :=
  List.casesOn xs [e] fun x rest =>
    if e.2.1 ≥ x.2.1 then e :: x :: rest else x :: insertDescCount e rest
termination_by structural xs

/-- Accumulate post-`Fold` surviving node counts across a list of `selectConst` caller pairs. -/
def sumSelSurvSz? {rs : List Ty} (ts : List Ty) (b : TFlat rs) (bSize p : Nat) (u : Ty)
    (ps : List (Val u × Val u)) (acc : Nat) : Option Nat :=
  List.casesOn ps (some acc) fun vv rest =>
    Option.casesOn (selPairSurvSz? ts b bSize p u vv.1 vv.2) none fun sz =>
      sumSelSurvSz? ts b bSize p u rest (acc + sz)
termination_by structural ps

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
      let hasCall := (scanSelJoinFlags {} b).1
      let rec tryParams (p : Nat) (us : List Ty) : Option (BlockSpecAct × Nat) :=
        List.casesOn us none fun u rest =>
          let next (_ : Unit) : Option (BlockSpecAct × Nat) := tryParams (p + 1) rest
          if !isSpecTy u then next ()
          else
            let imms : List (Val u) := calls.filterMap fun c =>
              ArgValOpt.casesOn ((c.drop p).headD .dyn) none
                (fun t' v => castTy t' u v) (fun _ _ _ => none)
            if imms.isEmpty then next ()
            else
              let sels : List (Val u × Val u) := calls.filterMap fun c =>
                ArgValOpt.casesOn ((c.drop p).headD .dyn) none (fun _ _ => none)
                  fun t' v1 v2 =>
                    Option.casesOn (castTy t' u v1) none fun u1 =>
                      Option.casesOn (castTy t' u v2) none fun u2 => some (u1, u2)
              let allNonImmSel :=
                !selfRec && !hasCall && !sels.isEmpty && imms.length + sels.length == total
              let selSurv? :=
                if allNonImmSel then sumSelSurvSz? ts b bSize p u sels 0 else none
              let selCovered := Option.casesOn selSurv? false fun s => s ≤ 54
              let counts := imms.foldl (fun acc v => addValCount v acc) []
              let resolving := counts.foldl (fun acc (v, cnt) =>
                let o := simSpecDetail 20 ts.length (initSpecSimEnv p u v 0 ts) b
                let res := o.resJnz || (selCovered && o.resSel)
                if res then insertDescCount (v, cnt, o.survSz) acc else acc) []
              if resolving.isEmpty then next ()
              else
                let allImmCovered := total == imms.length && resolving.length == counts.length
                let allSelAndImmCovered :=
                  selCovered && resolving.length == counts.length && counts.length ≤ 3
                let (selfImm, _) := countSelfImmJumps selfIdx p b
                let cloneOk := fun ((_, cnt, survSz) : Val u × Nat × Nat) =>
                  survSz ≤ 16 || (cnt ≥ 2 && survSz ≤ 28) ||
                    (selfRec && selfImm > 0 && survSz ≤ 36)
                let candidates :=
                  if (allImmCovered && resolving.length ≤ 3) || allSelAndImmCovered then resolving
                  else resolving.filter cloneOk
                if candidates.isEmpty then next ()
                else
                  let maxClones := if allImmCovered || allSelAndImmCovered then 3 else 2
                  let picked := candidates.take maxClones
                  let covered := picked.foldl (fun acc x => acc + x.2.1) 0
                  let keepOrig := total > covered
                  let addedSz := picked.foldl (fun acc x => acc + x.2.2) 0
                  let ok :=
                    if !keepOrig then
                      (picked.length == 1) ||
                      (picked.length == 2 && addedSz ≤ bSize + 24) ||
                      (picked.length == 3 && addedSz ≤ bSize + 32 && bSize ≤ 64)
                    else if allSelAndImmCovered then
                      addedSz + selSurv?.getD 0 ≤ bSize + 48
                    else
                      (!selfRec || selfImm > 0) &&
                      addedSz ≤ 40 &&
                      picked.all cloneOk
                  if !ok then next ()
                  else
                    let score := covered * 100 - addedSz
                    let act := .spec p u (picked.map (·.1)) keepOrig
                    Option.casesOn (next ()) (some (act, score)) fun ns =>
                      if score ≥ ns.2 then some (act, score) else some ns
      Option.casesOn (tryParams 0 ts) .keep Prod.fst

mutual
/-- Top-down `O(N)` `TFlat` planner building a `SpecPlan` from scoped `SpecStatTree`. -/
def buildSpecPlan {rs : List Ty} (nl : Nat) (stats : SpecStatTrie) (tf : TFlat rs) : SpecPlan :=
  TFlat.casesOn (motive_1 := fun _ => SpecPlan) tf
    (fun _ k => .node1 (buildSpecPlan nl stats.sub1 k))
    (fun _ k => .node1 (buildSpecPlan nl stats.sub1 k))
    (fun _ k => .node1 (buildSpecPlan nl stats.sub1 k))
    (fun _ _ k => .node1 (buildSpecPlan nl stats.sub1 k))
    (fun _ _ k => .node1 (buildSpecPlan nl stats.sub1 k))
    (fun _ _ _ _ k _ => .node1 (buildSpecPlan nl stats.sub1 k))
    (fun _ _ _ _ _ k => .node1 (buildSpecPlan nl stats.sub1 k))
    (fun _ _ _ _ k => .node1 (buildSpecPlan nl stats.sub1 k))
    (fun _ _ _ body k => .node2 (buildSpecPlan 1 stats.subT body) (buildSpecPlan nl stats.subE k))
    (fun _ t e => .node2 (buildSpecPlan nl stats.subT t) (buildSpecPlan nl stats.subE e))
    (fun _ _ => .leaf) (fun _ => .leaf) (fun _ _ _ => .leaf) .leaf
    (fun {sig} bs k =>
      let nl' := nl + sig.length
      let (gCalls, sbs, sk) := stats.grpParts
      let (acts, pbs) := buildSpecPlanB nl' sig.length 0 sbs gCalls bs
      .group acts pbs (buildSpecPlan nl' sk k))
termination_by structural tf

/-- Block-list companion of `buildSpecPlan`. -/
def buildSpecPlanB {rs : List Ty} (nl' len idx : Nat) (sbs : SpecStatTreeB)
    (gCalls : List (List (List ArgValOpt))) {s : List (List Ty)}
    (bs : TBlocks rs s) : List BlockSpecAct × SpecPlanB :=
  TBlocks.casesOn (motive_2 := fun _ _ => List BlockSpecAct × SpecPlanB) bs ([], .nil)
    fun {ts} {_} b rest =>
      let selfIdx := len - 1 - idx
      let act := chooseBlockSpecAct selfIdx ts b (gCalls.headD [])
      let pb := buildSpecPlan nl' sbs.hd b
      let (acts, pbs) := buildSpecPlanB nl' len (idx + 1) sbs.tl (gCalls.drop 1) rest
      (act :: acts, .cons pb pbs)
termination_by structural bs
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
    (args : Tup (Arg W) ts) (lbl : SpecL L ts) : Bool :=
  SpecL.casesOn (motive := fun _ => Bool) lbl (fun _ => true) fun m orig? clones =>
    Arg.casesOn (specGetTupMem m args) (fun _ => orig?.isSome) fun c =>
      clones.any (fun p => p.1 == c) || orig?.isSome

/-- Emit a `.jump` through a `SpecL L ts` (falling back to `.hlt` only if `canEmit = false`). -/
def SpecL.emit {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (args : Tup (Arg V) ts) (lbl : SpecL L ts) : Expr V L rs :=
  SpecL.casesOn (motive := fun _ => Expr V L rs) lbl (fun l => .jump l args)
    fun m orig? clones =>
      Arg.casesOn (specGetTupMem m args)
        (fun _ => Option.casesOn orig? .hlt fun lo => .jump lo args)
        fun c =>
          match clones.find? (fun p => p.1 == c) with
          | some (_, lc) => .jump lc (specDropTupMem m args)
          | none => Option.casesOn orig? .hlt fun lo => .jump lo args

/-- Tuple of immediate constants from `Tup Val ts`. -/
def specImmsTup {V : Ty → Type} {ts : List Ty} : Tup Val ts → Tup (Arg V) ts :=
  List.casesOn (motive := fun s => Tup Val s → Tup (Arg V) s) ts (fun _ => ()) fun _ _ xs =>
    (.imm xs.1, specImmsTup xs.2)
termination_by structural ts

/-- Extract `Tup Val ts` iff all operands in `Tup (Arg V) ts` are immediates. -/
def specTupImms? {V : Ty → Type} {ts : List Ty} : Tup (Arg V) ts → Option (Tup Val ts) :=
  List.casesOn (motive := fun s => Tup (Arg V) s → Option (Tup Val s)) ts (fun _ => some ())
    fun _ _ xs =>
      Arg.casesOn xs.1 (fun _ => none) fun c => (specTupImms? xs.2).map (c, ·)
termination_by structural ts

/-- Constant/copy/select reduction step over `Tup (Arg V) sig`. -/
def evalSpecLet? {V : Ty → Type} {sig dts : List Ty} (code : OpCode sig dts)
    (args : Tup (Arg V) sig) : Option (Tup (Arg V) dts) :=
  let fb {s r : List Ty} (c : OpCode s r) (a : Tup (Arg V) s) : Option (Tup (Arg V) r) :=
    if isSpecFoldOp c then ((specTupImms? a).bind c.eval?).map specImmsTup else none
  OpCode.casesOn (motive := fun s r _ => OpCode s r → Tup (Arg V) s → Option (Tup (Arg V) r)) code
    (fun _ _ a => some (a.1, ()))
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ _ _ _ => fb)
    (fun _ c a =>
      Arg.casesOn a.1 (fun _ => fb c a) fun b =>
        Bool.casesOn b (some (a.2.2.1, ())) (some (a.2.1, ())))
    (fun _ _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ _ => fb)
    (fun _ _ => fb) (fun _ _ _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ _ => fb) (fun _ _ => fb)
    fb fb fb (fun _ _ => fb) (fun _ => fb) (fun _ _ => fb) (fun _ _ _ => fb) (fun _ _ _ => fb)
    (fun _ _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ _ _ _ => fb) (fun _ _ => fb)
    (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) (fun _ => fb)
    (fun _ => fb)
    code args

/-- Slice `Tup L (as ++ bs)` into `(headLabels, tailLabels)`. -/
def splitSpecLabelTup {L : List Ty → Type} (as bs : List (List Ty)) :
    Tup L (as ++ bs) → Tup L as × Tup L bs :=
  List.casesOn (motive := fun s => Tup L (s ++ bs) → Tup L s × Tup L bs) as (fun js => ((), js))
    fun _ as' js =>
      let (hs, ts) := splitSpecLabelTup as' bs js.2
      ((js.1, hs), ts)
termination_by structural as

/-- Extract an optional label from a conditional singleton head of `Tup L`. -/
def splitOptSpecLabel {L : List Ty → Type} {ts : List Ty} (b : Bool) {rest : List (List Ty)} :
    Tup L ((if b then [ts] else []) ++ rest) → Option (L ts) × Tup L rest :=
  Bool.casesOn
    (motive := fun x => Tup L ((if x then [ts] else []) ++ rest) → Option (L ts) × Tup L rest) b
    (fun r => (none, r)) fun xs => (some xs.1, xs.2)

/-- Pair each constant value `v ∈ vals` with its corresponding allocated clone label. -/
def pairValsLabels {L : List Ty → Type} {ty : Ty} {ts' : List Ty} (vals : List (Val ty)) :
    Tup L (vals.map (fun _ => ts')) → List (Val ty × L ts') :=
  List.casesOn (motive := fun vs => Tup L (vs.map (fun _ => ts')) → List (Val ty × L ts')) vals
    (fun _ => []) fun v vs xs => (v, xs.1) :: pairValsLabels vs xs.2
termination_by structural vals

/-- Build `SpecL L ts` for `.spec`, indexed on `specMember? p ty ts`. -/
def mkSpecMemberLabel {L : List Ty → Type} (ts : List Ty) (ty : Ty) (vals : List (Val ty))
    (keepOrig : Bool) (sp : Option (Member ty ts)) :
    Tup L (specMemberSig ts ty vals keepOrig sp) → SpecL L ts :=
  Option.casesOn
    (motive := fun o => Tup L (specMemberSig ts ty vals keepOrig o) → SpecL L ts) sp
    (fun xs => .keep xs.1)
    fun m js =>
      let (orig?, clonesJs) := splitOptSpecLabel keepOrig js
      .spec m orig? (pairValsLabels vals clonesJs)

/-- Build `SpecL L ts` for one block given `act` and its allocated output labels. -/
def mkSpecActLabel {L : List Ty → Type} (ts : List Ty) (act : BlockSpecAct) :
    Tup L (specActSig ts act) → SpecL L ts :=
  BlockSpecAct.casesOn (motive := fun a => Tup L (specActSig ts a) → SpecL L ts) act
    (fun xs => .keep xs.1)
    fun p ty vals keepOrig js =>
      mkSpecMemberLabel ts ty vals keepOrig (specMember? p ty ts) js

/-- Build `Tup (SpecL L) sig` from allocated output labels `Tup L (specGroupSig acts sig)`. -/
def buildSpecLabels {L : List Ty → Type} (acts : List BlockSpecAct) (sig : List (List Ty)) :
    Tup L (specGroupSig acts sig) → Tup (SpecL L) sig :=
  List.casesOn (motive := fun s => Tup L (specGroupSig acts s) → Tup (SpecL L) s) sig
    (fun _ => ())
    fun ts sig' =>
      List.casesOn
        (motive := fun a => Tup L (specGroupSig a (ts :: sig')) → Tup (SpecL L) (ts :: sig')) acts
        (fun xs => (.keep xs.1, buildSpecLabels [] sig' xs.2))
        fun a acts' js =>
          let (headJs, tailJs) := splitSpecLabelTup (specActSig ts a) (specGroupSig acts' sig') js
          (mkSpecActLabel ts a headJs, buildSpecLabels acts' sig' tailJs)
termination_by structural sig

/-- Concatenate two `Blocks` lists. -/
def specBlocksAppend {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {s₁ s₂ : List (List Ty)} (bs₁ : Blocks V L rs s₁) (bs₂ : Blocks V L rs s₂) :
    Blocks V L rs (s₁ ++ s₂) :=
  Blocks.casesOn (motive_2 := fun s _ => Blocks V L rs (s ++ s₂)) bs₁ bs₂ fun b rest =>
    .cons b (specBlocksAppend rest bs₂)
termination_by structural bs₁

/-- Conditionally prepend a block. -/
def condConsSpecBlock {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty} (b : Bool)
    (blk : Unit → Tup V ts → Expr V L rs) {rest : List (List Ty)} (tl : Blocks V L rs rest) :
    Blocks V L rs ((if b then [ts] else []) ++ rest) :=
  Bool.casesOn (motive := fun x => Blocks V L rs ((if x then [ts] else []) ++ rest)) b
    tl (.cons (blk ()) tl)

/-- Emit specialized blocks for `vals : List (Val ty)`. -/
def mapSpecBlocks {V : Ty → Type} {L : List Ty → Type} {rs ts' : List Ty} {ty : Ty}
    (vals : List (Val ty)) (f : Val ty → Tup V ts' → Expr V L rs) :
    Blocks V L rs (vals.map (fun _ => ts')) :=
  List.casesOn (motive := fun vs => Blocks V L rs (vs.map (fun _ => ts'))) vals .nil
    fun v vs => .cons (f v) (mapSpecBlocks vs f)
termination_by structural vals

/-- Fallback `.hlt` blocks for mismatched plan branches rejected by `validateSpecPlan`. -/
def mkSpecHltBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sig : List (List Ty)) : Blocks V L rs sig :=
  List.casesOn (motive := fun s => Blocks V L rs s) sig .nil fun _ sig' =>
    .cons (fun _ => .hlt) (mkSpecHltBlocks sig')
termination_by structural sig

/-- Emit block(s) for `.spec`, indexed on `specMember? p ty ts`. -/
def mkSpecCurBlocks {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty} {ty : Ty}
    (keepOrig : Bool) (vals : List (Val ty))
    (rwOrig : Tup V ts → Expr V L rs)
    (rwVal : (m : Member ty ts) → Val ty → Tup V (specEraseMem m) → Expr V L rs)
    (sp : Option (Member ty ts)) :
    Blocks V L rs (specMemberSig ts ty vals keepOrig sp) :=
  Option.casesOn (motive := fun o => Blocks V L rs (specMemberSig ts ty vals keepOrig o)) sp
    (.cons rwOrig .nil)
    fun m => condConsSpecBlock keepOrig (fun () => rwOrig) (mapSpecBlocks vals (rwVal m))

mutual
/-- Single-pass `O(N)` validator for `SpecPlan`, verifying structure and checking every
reachable `.jump` has `j.canEmit (flattenArgs args) = true`. -/
def validateSpecPlan {rs : List Ty} (plan : SpecPlan)
    (e : Expr (Arg UnitV) SpecValidL rs) : Bool :=
  SpecPlan.casesOn (motive_1 := fun _ => Bool) plan
    (Expr.casesOn (motive_1 := fun _ => Bool) e
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
      (fun j args => j.canEmit (flattenArgs args))
      (fun _ => true) (fun _ _ _ => true) true (fun _ _ => false))
    (fun pk =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun {dts} ⟨code, args⟩ k =>
          let args' := flattenArgs args
          Option.casesOn (evalSpecLet? code args')
            (validateSpecPlan pk (k (toArgTup (Tup.units dts))))
            fun out => validateSpecPlan pk (k out))
        (fun _ k => validateSpecPlan pk (k (.var ())))
        (fun _ k => validateSpecPlan pk (k (.var ())))
        (fun _ _ k => validateSpecPlan pk (k (.var ())))
        (fun _ _ k => validateSpecPlan pk k)
        (fun _ _ bs _ k _ => validateSpecPlan pk (k (toArgTup (Tup.units bs))))
        (fun _ _ bs _ _ k => validateSpecPlan pk (k (toArgTup (Tup.units bs))))
        (fun _ _ bs _ k => validateSpecPlan pk (k (toArgTup (Tup.units bs))))
        (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ => false)
        (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false))
    (fun pt pe =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
        (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
        (fun _ _ _ _ _ => false)
        (fun _ _ {ts} body k =>
          validateSpecPlan pt (body (.var ()) (.keep ())) &&
          validateSpecPlan pe (k (toArgTup (Tup.units ts))))
        (fun c t e' =>
          Arg.casesOn (flattenArg c)
            (fun _ => validateSpecPlan pt t && validateSpecPlan pe e')
            fun bv => Bool.casesOn bv (validateSpecPlan pe e') (validateSpecPlan pt t))
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false))
    (fun acts pbs pk =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
        (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
        (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
        (fun {sig} bodies k =>
          let ls := buildSpecLabels acts sig (Tup.units (specGroupSig acts sig))
          validateSpecBlocks acts pbs (bodies ls) && validateSpecPlan pk (k ls)))
termination_by structural plan

/-- Validate block branches under `pbs` matching `rewriteSpecBlocks`. -/
def validateSpecBlocks {rs : List Ty} (acts : List BlockSpecAct) (pbs : SpecPlanB)
    {sig : List (List Ty)} (bs : Blocks (Arg UnitV) SpecValidL rs sig) : Bool :=
  SpecPlanB.casesOn (motive_2 := fun _ => Bool) pbs
    (Blocks.casesOn (motive_2 := fun _ _ => Bool) bs (List.casesOn acts true fun _ _ => false)
      fun _ _ => false)
    fun pb pbs' =>
      Blocks.casesOn (motive_2 := fun _ _ => Bool) bs false fun {ts} {_} b rest =>
        List.casesOn acts false fun a acts' =>
          let bodyOk := BlockSpecAct.casesOn a
            (validateSpecPlan pb (b (toArgTup (Tup.units ts))))
            fun p ty vals keepOrig =>
              match specMember? p ty ts with
              | none => validateSpecPlan pb (b (toArgTup (Tup.units ts)))
              | some m =>
                (!keepOrig || validateSpecPlan pb (b (toArgTup (Tup.units ts)))) &&
                let base := toArgTup (Tup.units (specEraseMem m))
                vals.all (fun v => validateSpecPlan pb (b (specInsertTupMem m (.imm v) base)))
          bodyOk && validateSpecBlocks acts' pbs' rest
termination_by structural pbs
end

mutual
/-- Single-pass verified PHOAS rewriter for constant-arg join specialization. -/
def rewriteSpecExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (plan : SpecPlan)
    (e : Expr (Arg V) (SpecL L) rs) : Expr V L rs :=
  SpecPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan
    (Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
      (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun j args => j.emit (flattenArgs args))
      (fun vs => .ret (flattenArgs vs)) (fun f _ args => .exit f (flattenArgs args))
      .hlt (fun _ _ => .hlt))
    (fun pk =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun ⟨code, args⟩ k =>
          let args' := flattenArgs args
          Option.casesOn (evalSpecLet? code args')
            (.let_ ⟨code, args'⟩ fun xs => rewriteSpecExpr pk (k (toArgTup xs)))
            fun out => rewriteSpecExpr pk (k out))
        (fun sym k => .roAddr sym fun v => rewriteSpecExpr pk (k (.var v)))
        (fun sym k => .fnAddr sym fun v => rewriteSpecExpr pk (k (.var v)))
        (fun t a k => .load t (flattenArg a) fun v => rewriteSpecExpr pk (k (.var v)))
        (fun v a k => .store (flattenArg v) (flattenArg a) (rewriteSpecExpr pk k))
        (fun f _ _ args k h =>
          .call f (hint := h) (flattenArgs args) fun xs => rewriteSpecExpr pk (k (toArgTup xs)))
        (fun tbl _ _ idx args k =>
          .callTable tbl (flattenArg idx) (flattenArgs args) fun xs =>
            rewriteSpecExpr pk (k (toArgTup xs)))
        (fun fn _ _ args k =>
          .callInd (flattenArg fn) (flattenArgs args) fun xs =>
            rewriteSpecExpr pk (k (toArgTup xs)))
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt) (fun _ _ => .hlt)
        (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun pt pe =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt)
        (fun size align _ body k =>
          .stackalloc size align
            (fun p d => rewriteSpecExpr pt (body (.var p) (.keep d)))
            (fun xs => rewriteSpecExpr pe (k (toArgTup xs))))
        (fun c t e' =>
          Arg.casesOn (flattenArg c)
            (fun v => .jnz (.var v) (rewriteSpecExpr pt t) (rewriteSpecExpr pe e'))
            fun bv => Bool.casesOn bv (rewriteSpecExpr pe e') (rewriteSpecExpr pt t))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun acts pbs pk =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt
        (fun {sig} bodies k =>
          .group (sig := specGroupSig acts sig)
            (fun Js =>
              let ls := buildSpecLabels acts sig Js
              rewriteSpecBlocks acts pbs (bodies ls))
            (fun Js =>
              let ls := buildSpecLabels acts sig Js
              rewriteSpecExpr pk (k ls))))
termination_by structural plan

/-- Emit specialized/kept blocks under `acts` and `pbs`. -/
def rewriteSpecBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List BlockSpecAct) (pbs : SpecPlanB) {sig : List (List Ty)}
    (bs : Blocks (Arg V) (SpecL L) rs sig) : Blocks V L rs (specGroupSig acts sig) :=
  Blocks.casesOn (motive_2 := fun s _ => Blocks V L rs (specGroupSig acts s)) bs
    (mkSpecHltBlocks (specGroupSig acts []))
    fun {ts} {sig'} b rest =>
      List.casesOn (motive := fun a => Blocks V L rs (specGroupSig a (ts :: sig'))) acts
        (mkSpecHltBlocks (specGroupSig [] (ts :: sig')))
        fun a acts' =>
          SpecPlanB.casesOn
            (motive_2 := fun _ => Blocks V L rs (specGroupSig (a :: acts') (ts :: sig'))) pbs
            (mkSpecHltBlocks (specGroupSig (a :: acts') (ts :: sig')))
            fun pb pbs' =>
              let cur : Blocks V L rs (specActSig ts a) :=
                BlockSpecAct.casesOn (motive := fun x => Blocks V L rs (specActSig ts x)) a
                  (.cons (fun xs => rewriteSpecExpr pb (b (toArgTup xs))) .nil)
                  fun p ty vals keepOrig =>
                    mkSpecCurBlocks keepOrig vals
                      (fun xs => rewriteSpecExpr pb (b (toArgTup xs)))
                      (fun m v xs =>
                        rewriteSpecExpr pb (b (specInsertTupMem m (.imm v) (toArgTup xs))))
                      (specMember? p ty ts)
              specBlocksAppend cur (rewriteSpecBlocks acts' pbs' rest)
termination_by structural pbs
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
