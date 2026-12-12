module

public import LeanQbe.T.OptUtil

/-!
# Linear Plan-Guided PHOAS Join-Group Simplification (`Func.simplifyGroupPlan`)

Two-phase `O(N)` PHOAS `.group` simplification pass (avoiding `O(3^d)` bottom-up re-traversal):

1. **Phase 1 (untrusted `TFlat` bottom-up oracle, `SgpImpl.buildPlan`)**: reifies `f` once via
   `reifyFunc`, computes exact post-simplification jump counts (`JumpMap`, small-to-large `Trie Nat`
   merge), AST node counts (`exprSizeJ`-identical), and tail-jump targets bottom-up in a single
   linear pass, emitting a structural `SimpPlan` tree with per-`.group` actions:
   - `GroupAct.unwrap`: dead-group elimination (`0` reachable blocks);
   - `GroupAct.splice idx`: non-recursive single-block tail-jump or single-use (`count == 1`)
     block splicing;
   - `GroupAct.filter keep`: dead-block elimination / label rebinding.
2. **Phase 2 (verified single-pass PHOAS validator + rewriter)**:
   - `validatePlan`: single `O(N)` pass at `(UnitV, BoolL)` verifying plan structure and proving no
     reachable `.jump` targets a dropped (`.dead`) label;
   - `rewriteExpr`: single-pass PHOAS rewriter using `PlanL V L rs` (`.keep` / `.dead` / `.splice`),
     with zero `substLabels`, `spliceBlock`, `OptV`, or `OuterWf` re-traversals.

Correctness (`LeanQbe/T/SimplifyGroupPlanLemmas.lean`): `Func.simplifyGroupWithPlan_wf`,
`Func.simplifyGroupWithPlan_spec`, `Func.simplifyGroupPlan_wf`, `Func.simplifyGroupPlan_spec`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

namespace SgpImpl

/-! ## Structured simplification plan tree (`SimpPlan`) -/

/-- Planned transformation for a single `.group` node. -/
inductive GroupAct : Type
  | unwrap
  | splice (idx : Nat)
  | filter (keep : List Bool)
  deriving DecidableEq, Repr

mutual
/-- Structural simplification plan tree mirroring an `Expr`. -/
inductive SimpPlan : Type
  | leaf
  | node1 (k : SimpPlan)
  | node2 (t e : SimpPlan)
  | group (act : GroupAct) (bs : SimpPlanB) (k : SimpPlan)
  deriving DecidableEq, Repr

/-- Structural simplification plan list mirroring `Blocks`. -/
inductive SimpPlanB : Type
  | nil
  | cons (b : SimpPlan) (bs : SimpPlanB)
  deriving DecidableEq, Repr
end

/-! ## Phase 1: Untrusted `O(N)` bottom-up `TFlat` planner -/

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
  else match m.keys with
  | [k] => if lo ≤ k && k < lo + len then .empty else m
  | _ =>
    let rec go (t : Trie Nat) (cur : Nat) : Nat → Trie Nat
      | 0 => t
      | rem + 1 =>
        let t' := if (t.find? cur).isSome then t.erase cur else t
        go t' (cur + 1) rem
    ⟨go m.trie lo len, m.keys, m.card⟩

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

/-- Collect local label levels in `[lo, lo + len)` with nonzero jump count in `m`. -/
def collectLocal (lo len : Nat) (m : JumpMap) : List Nat :=
  let rec go (cur : Nat) : Nat → List Nat → List Nat
    | 0, acc => acc
    | rem + 1, acc =>
      let acc' := if m.get cur > 0 then cur :: acc else acc
      go (cur + 1) rem acc'
  go lo len []

/-- Exact post-simplification bottom-up summary of a `TFlat` subtree. -/
structure PlanInfo where
  jumps : JumpMap
  size : Nat
  tailJump : Option (Nat × List Ty)
  changed : Bool

/-- Build `(blockId, localSuccs)` adjacency list from precomputed block summaries. -/
def buildAdj (lo len : Nat) : Nat → List (List Ty × PlanInfo) → List (Nat × List Nat)
  | _, [] => []
  | id, (_, bi) :: rest => (id, collectLocal lo len bi.jumps) :: buildAdj lo len (id + 1) rest

/-- Build the boolean keep mask and kept block indices in positional order `0 .. len - 1`. -/
def buildKeepInfo (nl : Nat) (reach : List Nat) :
    Nat → List (List Ty × PlanInfo) → List Bool × List Nat
  | _, [] => ([], [])
  | idx, _ :: rest =>
    let (mask, idxs) := buildKeepInfo nl reach (idx + 1) rest
    if reach.contains (nl + idx) then (true :: mask, idx :: idxs)
    else (false :: mask, idxs)

/-- Merge `jumps`, sum `size`, and OR `changed` across all kept blocks. -/
def mergeKeptBlocks (nl len : Nat) :
    List Bool → List (List Ty × PlanInfo) → JumpMap → Nat → Bool → JumpMap × Nat × Bool
  | true :: ks, (_, bi) :: rest, jAcc, sAcc, cAcc =>
    mergeKeptBlocks nl len ks rest
      (jAcc.merge (bi.jumps.eraseRange nl len)) (sAcc + bi.size) (cAcc || bi.changed)
  | false :: ks, _ :: rest, jAcc, sAcc, _ =>
    mergeKeptBlocks nl len ks rest jAcc sAcc true
  | _, _, jAcc, sAcc, cAcc => (jAcc, sAcc, cAcc)

/-- Look up the `idx`-th `(ts, PlanInfo)` entry from a block summary list. -/
def getBlockInfo? : Nat → List (List Ty × PlanInfo) → Option (List Ty × PlanInfo)
  | _, [] => none
  | 0, x :: _ => some x
  | n + 1, _ :: rest => getBlockInfo? n rest

/-- Decide the `GroupAct` and post-simplification `PlanInfo` for a `.group` node. -/
def decideGroup (nl : Nat) (sig : List (List Ty))
    (pbs : SimpPlanB) (bis : List (List Ty × PlanInfo))
    (pk : SimpPlan) (ik : PlanInfo) : SimpPlan × PlanInfo :=
  match sig, bis with
  | [], [] =>
    (.group .unwrap pbs pk, ⟨ik.jumps, ik.size, ik.tailJump, true⟩)
  | [ts], [(_, ib)] =>
    let kc := ik.jumps.get nl
    if kc == 0 then
      (.group .unwrap pbs pk, ⟨ik.jumps.eraseRange nl 1, ik.size, ik.tailJump, true⟩)
    else
      let selfRec := ib.jumps.get nl != 0
      let isTail := match ik.tailJump with
        | some (id, ts') => id == nl && Ty.listBeq ts' ts
        | none => false
      let jumps := (ik.jumps.eraseRange nl 1).merge (ib.jumps.eraseRange nl 1)
      if !selfRec && (isTail || kc == 1) then
        let tj := if isTail then ib.tailJump else none
        (.group (.splice 0) pbs pk, ⟨jumps, ik.size - 1 + ib.size, tj, true⟩)
      else
        (.group (.filter [true]) pbs pk,
          ⟨jumps, 1 + ib.size + ik.size, none, ib.changed || ik.changed⟩)
  | _, _ =>
    let len := sig.length
    let init := collectLocal nl len ik.jumps
    let adj := buildAdj nl len nl bis
    let reach := reachFixpoint forwardReachStep adj (len + 1) init
    let (keep, keptIdxs) := buildKeepInfo nl reach 0 bis
    match keptIdxs with
    | [] =>
      (.group .unwrap pbs pk, ⟨ik.jumps.eraseRange nl len, ik.size, ik.tailJump, true⟩)
    | [idx] =>
      match getBlockInfo? idx bis with
      | some (ts, ib) =>
        let jId := nl + idx
        let kc := ik.jumps.get jId
        let selfRec := ib.jumps.get jId != 0
        let isTail := match ik.tailJump with
          | some (id, ts') => id == jId && Ty.listBeq ts' ts
          | none => false
        let jumps := (ik.jumps.eraseRange nl len).merge (ib.jumps.eraseRange nl len)
        if !selfRec && (isTail || kc == 1) then
          let tj := if isTail then ib.tailJump else none
          (.group (.splice idx) pbs pk, ⟨jumps, ik.size - 1 + ib.size, tj, true⟩)
        else
          let anyDrop := keep.any (!·)
          (.group (.filter keep) pbs pk,
            ⟨jumps, 1 + ib.size + ik.size, none, anyDrop || ib.changed || ik.changed⟩)
      | none =>
        let (jumps, sumSz, ch) :=
          mergeKeptBlocks nl len keep bis (ik.jumps.eraseRange nl len) 0 ik.changed
        (.group (.filter keep) pbs pk, ⟨jumps, 1 + sumSz + ik.size, none, ch⟩)
    | _ =>
      let (jumps, sumSz, ch) :=
        mergeKeptBlocks nl len keep bis (ik.jumps.eraseRange nl len) 0 ik.changed
      (.group (.filter keep) pbs pk, ⟨jumps, 1 + sumSz + ik.size, none, ch⟩)

mutual
/-- Single-pass bottom-up planner over `TFlat rs` tracking enclosing label depth `nl`. -/
def buildPlan {rs : List Ty} (nl : Nat) : TFlat rs → SimpPlan × PlanInfo
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    let (pk, ik) := buildPlan nl k
    (.node1 pk, ⟨ik.jumps, 1 + ik.size, none, ik.changed⟩)
  | .stackalloc _ _ _ body k =>
    let (pb, ib) := buildPlan 1 body
    let (pk, ik) := buildPlan nl k
    (.node2 pb pk, ⟨ik.jumps, 1 + ib.size + ik.size, none, ib.changed || ik.changed⟩)
  | .jnz _ t e =>
    let (pt, it) := buildPlan nl t
    let (pe, ie) := buildPlan nl e
    (.node2 pt pe,
      ⟨it.jumps.merge ie.jumps, 1 + it.size + ie.size, none, it.changed || ie.changed⟩)
  | .jump (ts := ts) j _ =>
    if j < nl then
      let lvl := nl - 1 - j
      (.leaf, ⟨JumpMap.singleton lvl, 1, some (lvl, ts), false⟩)
    else
      (.leaf, ⟨.empty, 1, none, false⟩)
  | .ret _ | .exit _ _ | .hlt =>
    (.leaf, ⟨.empty, 1, none, false⟩)
  | .group (sig := sig) bodies k =>
    let nl' := nl + sig.length
    let (pbs, bis) := buildPlanB nl' bodies
    let (pk, ik) := buildPlan nl' k
    decideGroup nl sig pbs bis pk ik

/-- Block-list companion of `buildPlan`. -/
def buildPlanB {rs : List Ty} (nl : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → SimpPlanB × List (List Ty × PlanInfo)
  | _, .nil => (.nil, [])
  | _, .cons (ts := ts) b bs =>
    let (pb, ib) := buildPlan nl b
    let (pbs, bis) := buildPlanB nl bs
    (.cons pb pbs, (ts, ib) :: bis)
end

/-! ## Phase 2: Verified `O(N)` plan validator & single-pass PHOAS rewriter -/

/-- Unit variable representation used by `validatePlan`. -/
abbrev UnitV : Ty → Type := fun _ => Unit

/-- Boolean label-liveness representation used by `validatePlan` (`true` = live, `false` = dead). -/
abbrev BoolL : List Ty → Type := fun _ => Bool

/-- Single-pass PHOAS label representation for `rewriteExpr`. -/
inductive PlanL (V : Ty → Type) (L : List Ty → Type) (rs : List Ty) : List Ty → Type
  | keep {ts : List Ty} (l : L ts) : PlanL V L rs ts
  | dead {ts : List Ty} : PlanL V L rs ts
  | splice {ts : List Ty} (body : Tup (Arg V) ts → Expr V L rs) : PlanL V L rs ts

/-- Tuple of `false` (dead) boolean labels matching `sig`. -/
def allFalse : (sig : List (List Ty)) → Tup BoolL sig
  | [] => ()
  | _ :: sig => (false, allFalse sig)

/-- Tuple with `true` at position `idx` and `false` elsewhere. -/
def oneTrue : Nat → (sig : List (List Ty)) → Tup BoolL sig
  | _, [] => ()
  | 0, _ :: sig => (true, allFalse sig)
  | idx + 1, _ :: sig => (false, oneTrue idx sig)

/-- Convert a boolean mask into a `Tup BoolL sig` (padding short masks with `false`). -/
def boolTup : List Bool → (sig : List (List Ty)) → Tup BoolL sig
  | _, [] => ()
  | [], _ :: sig => (false, allFalse sig)
  | k :: ks, _ :: sig => (k, boolTup ks sig)

/-- Tuple of `.dead` labels matching `sig`. -/
def deadTup {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (sig : List (List Ty)) → Tup (PlanL V L rs) sig
  | [] => ()
  | _ :: sig => (.dead, deadTup sig)

/-- Filter a group signature `sig` by boolean mask `ks`. -/
def filterSig (ks : List Bool) (sig : List (List Ty)) : List (List Ty) :=
  match sig with
  | [] => []
  | ts :: sig' =>
    match ks with
    | true :: ks' => ts :: filterSig ks' sig'
    | false :: ks' => filterSig ks' sig'
    | [] => []
termination_by structural sig

/-- Expand kept output labels `Tup L (filterSig ks sig)` to `Tup (PlanL V L rs) sig`. -/
def expandKeepLabels {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (ks : List Bool) → (sig : List (List Ty)) → Tup L (filterSig ks sig) →
    Tup (PlanL V L rs) sig
  | _, [], () => ()
  | [], _ :: sig, () => (.dead, deadTup sig)
  | true :: ks, _ :: sig, (j, js) => (.keep j, expandKeepLabels ks sig js)
  | false :: ks, _ :: sig, js => (.dead, expandKeepLabels ks sig js)

/-! ## Canonical first-order `TFlat` validator & rewriter (`validatePlanFlat`, `rewriteExprFlat`) -/

/-- Insert a type-tagged tuple into a de Bruijn level `Trie` environment. -/
def sgpInsertTup {α : Type} {W : α → Type} (depth : Nat) (env : Trie ((a : α) × W a)) :
    {ts : List α} → Tup W ts → Trie ((a : α) × W a)
  | [], () => env
  | a :: _, (w, ws) => sgpInsertTup (depth + 1) (env.insert depth ⟨a, w⟩) ws

/-- Initialize a `Trie` environment for parameter types `as`. -/
def sgpInitEnv {W : Ty → Type} (fresh : ∀ {t : Ty}, K t → Nat → W t) (as : List Ty) :
    Trie ((t : Ty) × W t) :=
  sgpInsertTup 0 .empty (tupFreshWith fresh as (Tup.levels as 0) 0)

/-- Resolve an input operand `Arg K t` in a level-indexed variable `Trie`. -/
def sgpResolveArg (depth : Nat) (env : Trie ((t : Ty) × Arg K t))
    {t : Ty} : Arg K t → Arg (Arg K) t
  | .imm c => .imm c
  | .var idx =>
    match env.find? (depth - 1 - idx) with
    | some ⟨t', w⟩ =>
      match castTy t' t w with
      | some w' => .var w'
      | none => .imm default
    | none => .imm default

/-- Tuple companion of `sgpResolveArg`. -/
def sgpResolveArgs (depth : Nat) (env : Trie ((t : Ty) × Arg K t)) :
    {ts : List Ty} → Tup (Arg K) ts → Tup (Arg (Arg K)) ts
  | [], () => ()
  | _ :: _, (a, as) => (sgpResolveArg depth env a, sgpResolveArgs depth env as)

/-- Resolve a `BoolL` flag in a level-indexed label `Trie`. -/
def sgpResolveBoolL (depth : Nat) (env : Trie ((ts : List Ty) × BoolL ts))
    (ts : List Ty) (j : Nat) : Bool :=
  match env.find? (depth - 1 - j) with
  | some ⟨ts', b⟩ =>
    match listTyDecEq ts' ts with
    | isTrue _ => b
    | isFalse _ => false
  | none => false

/-- First-order `PlanL` payload matching PHOAS `PlanL`. -/
inductive PlanLFlat (rs : List Ty) : List Ty → Type
  | keep {ts : List Ty} (outLbl : Nat) : PlanLFlat rs ts
  | dead {ts : List Ty} : PlanLFlat rs ts
  | splice {ts : List Ty} (body : Nat → Nat → Tup (Arg K) ts → TFlat rs) : PlanLFlat rs ts

/-- Resolve a `PlanLFlat` entry in a level-indexed label `Trie`. -/
def sgpResolvePlanL {rs : List Ty} (depth : Nat) (env : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (ts : List Ty) (j : Nat) : PlanLFlat rs ts :=
  match env.find? (depth - 1 - j) with
  | some ⟨ts', l⟩ =>
    match listTyDecEq ts' ts with
    | isTrue eq => eq ▸ l
    | isFalse _ => .dead
  | none => .dead

/-- Tuple of `.dead` `PlanLFlat` labels matching `sig`. -/
def deadTupFlat {rs : List Ty} : (sig : List (List Ty)) → Tup (PlanLFlat rs) sig
  | [] => ()
  | _ :: sig => (.dead, deadTupFlat sig)

/-- Expand kept output label levels `Tup KL (filterSig ks sig)` to `Tup (PlanLFlat rs)`. -/
def expandKeepFlat {rs : List Ty} :
    (ks : List Bool) → (sig : List (List Ty)) → Tup KL (filterSig ks sig) → Tup (PlanLFlat rs) sig
  | _, [], () => ()
  | [], _ :: sig, () => (.dead, deadTupFlat sig)
  | true :: ks, _ :: sig, (j, js) => (.keep j, expandKeepFlat ks sig js)
  | false :: ks, _ :: sig, js => (.dead, expandKeepFlat ks sig js)

/-- Fallback `.hlt` `TBlocks` for structural plan-mismatch cases. -/
def mkHltTBlocks {rs : List Ty} : (sig : List (List Ty)) → TBlocks rs sig
  | [] => .nil
  | _ :: sig => .cons .hlt (mkHltTBlocks sig)

mutual
/-- Single-pass `O(N)` validator checking plan structure and verifying no reachable `.jump`
targets a dropped (`.dead`) label directly on `TFlat`. -/
def validatePlanFlat {rs : List Ty} (plan : SimpPlan)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts)) : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    match plan with | .node1 pk => validatePlanFlat pk inLD inLE k | _ => false
  | .stackalloc _ _ ts body k =>
    match plan with
    | .node2 pb pk =>
      validatePlanFlat pb 1 (Trie.empty.insert 0 ⟨ts, true⟩) body &&
      validatePlanFlat pk inLD inLE k
    | _ => false
  | .jnz _ t e =>
    match plan with
    | .node2 pt pe => validatePlanFlat pt inLD inLE t && validatePlanFlat pe inLD inLE e
    | _ => false
  | .jump (ts := ts) j _ =>
    match plan with | .leaf => sgpResolveBoolL inLD inLE ts j | _ => false
  | .ret _ | .exit _ _ | .hlt =>
    match plan with | .leaf => true | _ => false
  | .group (sig := sig) bodies k =>
    match plan with
    | .group .unwrap _ pk =>
      validatePlanFlat pk (inLD + sig.length) (sgpInsertTup inLD inLE (allFalse sig)) k
    | .group (.splice idx) pbs pk =>
      let inLD' := inLD + sig.length
      validateSpliceBlockFlat idx pbs inLD' (sgpInsertTup inLD inLE (allFalse sig)) bodies &&
      validatePlanFlat pk inLD' (sgpInsertTup inLD inLE (oneTrue idx sig)) k
    | .group (.filter keep) pbs pk =>
      let inLD' := inLD + sig.length
      let ls := boolTup keep sig
      let inLE' := sgpInsertTup inLD inLE ls
      validateFilteredBlocksFlat keep pbs inLD' inLE' bodies &&
      validatePlanFlat pk inLD' inLE' k
    | _ => false
termination_by structural plan

/-- Validate the single spliced block at index `idx` directly on `TBlocks`. -/
def validateSpliceBlockFlat {rs : List Ty} (idx : Nat) (pbs : SimpPlanB)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | [], .nil => false
  | _ :: _, .cons b bs =>
    match idx, pbs with
    | 0, .cons pb _ => validatePlanFlat pb inLD inLE b
    | idx' + 1, .cons _ pbs' => validateSpliceBlockFlat idx' pbs' inLD inLE bs
    | _, .nil => false
termination_by structural pbs

/-- Validate every kept block in a `.filter keep` group directly on `TBlocks`. -/
def validateFilteredBlocksFlat {rs : List Ty} (ks : List Bool) (pbs : SimpPlanB)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | [], .nil =>
    match ks, pbs with | [], .nil => true | _, _ => false
  | _ :: _, .cons b bs =>
    match ks, pbs with
    | true :: ks', .cons pb pbs' =>
      validatePlanFlat pb inLD inLE b && validateFilteredBlocksFlat ks' pbs' inLD inLE bs
    | false :: ks', .cons _ pbs' =>
      validateFilteredBlocksFlat ks' pbs' inLD inLE bs
    | _, _ => false
termination_by structural pbs
end

mutual
/-- Single-pass structural `TFlat` rewriter guided by `SimpPlan` using `PlanLFlat` output-depth
closures (`0` shifts, `termination_by structural`). -/
def rewriteExprFlat {rs : List Ty} (plan : SimpPlan)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (outVD outLD : Nat) : TFlat rs → TFlat rs
  | .let_ (ts := ts) op k =>
    match plan with
    | .node1 pk =>
      let args' := flattenArgs (sgpResolveArgs inVD inVE op.args)
      .let_ ⟨op.code, idxArgs outVD args'⟩
        (rewriteExprFlat pk (inVD + ts.length)
          (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
          inLD inLE (outVD + ts.length) outLD k)
    | _ => .hlt
  | .roAddr sym k =>
    match plan with
    | .node1 pk =>
      .roAddr sym
        (rewriteExprFlat pk (inVD + 1)
          (sgpInsertTup (ts := [i64]) inVD inVE (.var outVD, ()))
          inLD inLE (outVD + 1) outLD k)
    | _ => .hlt
  | .fnAddr sym k =>
    match plan with
    | .node1 pk =>
      .fnAddr sym
        (rewriteExprFlat pk (inVD + 1)
          (sgpInsertTup (ts := [i64]) inVD inVE (.var outVD, ()))
          inLD inLE (outVD + 1) outLD k)
    | _ => .hlt
  | .load t a k =>
    match plan with
    | .node1 pk =>
      let a' := flattenArg (sgpResolveArg inVD inVE a)
      .load t (idxArg outVD a')
        (rewriteExprFlat pk (inVD + 1)
          (sgpInsertTup (ts := [t]) inVD inVE (.var outVD, ()))
          inLD inLE (outVD + 1) outLD k)
    | _ => .hlt
  | .store v a k =>
    match plan with
    | .node1 pk =>
      let v' := flattenArg (sgpResolveArg inVD inVE v)
      let a' := flattenArg (sgpResolveArg inVD inVE a)
      .store (idxArg outVD v') (idxArg outVD a')
        (rewriteExprFlat pk inVD inVE inLD inLE outVD outLD k)
    | _ => .hlt
  | .call f bs (hint := h) args k =>
    match plan with
    | .node1 pk =>
      let args' := flattenArgs (sgpResolveArgs inVD inVE args)
      .call f bs (hint := h) (idxArgs outVD args')
        (rewriteExprFlat pk (inVD + bs.length)
          (sgpInsertTup inVD inVE (toArgTup (Tup.levels bs outVD)))
          inLD inLE (outVD + bs.length) outLD k)
    | _ => .hlt
  | .callTable tbl bs idx args k =>
    match plan with
    | .node1 pk =>
      let idx' := flattenArg (sgpResolveArg inVD inVE idx)
      let args' := flattenArgs (sgpResolveArgs inVD inVE args)
      .callTable tbl bs (idxArg outVD idx') (idxArgs outVD args')
        (rewriteExprFlat pk (inVD + bs.length)
          (sgpInsertTup inVD inVE (toArgTup (Tup.levels bs outVD)))
          inLD inLE (outVD + bs.length) outLD k)
    | _ => .hlt
  | .callInd fn bs args k =>
    match plan with
    | .node1 pk =>
      let fn' := flattenArg (sgpResolveArg inVD inVE fn)
      let args' := flattenArgs (sgpResolveArgs inVD inVE args)
      .callInd (idxArg outVD fn') bs (idxArgs outVD args')
        (rewriteExprFlat pk (inVD + bs.length)
          (sgpInsertTup inVD inVE (toArgTup (Tup.levels bs outVD)))
          inLD inLE (outVD + bs.length) outLD k)
    | _ => .hlt
  | .stackalloc size align ts body k =>
    match plan with
    | .node2 pb pk =>
      .stackalloc size align ts
        (rewriteExprFlat pb (inVD + 1)
          (sgpInsertTup (ts := [i64]) inVD inVE (.var outVD, ()))
          1 (Trie.empty.insert 0 ⟨ts, .keep 0⟩) (outVD + 1) 1 body)
        (rewriteExprFlat pk (inVD + ts.length)
          (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
          inLD inLE (outVD + ts.length) outLD k)
    | _ => .hlt
  | .jnz c t e =>
    match plan with
    | .node2 pt pe =>
      let c' := flattenArg (sgpResolveArg inVD inVE c)
      .jnz (idxArg outVD c')
        (rewriteExprFlat pt inVD inVE inLD inLE outVD outLD t)
        (rewriteExprFlat pe inVD inVE inLD inLE outVD outLD e)
    | _ => .hlt
  | .jump (ts := ts) j args =>
    match plan with
    | .leaf =>
      let args' := flattenArgs (sgpResolveArgs inVD inVE args)
      match sgpResolvePlanL inLD inLE ts j with
      | .keep outLbl => .jump (outLD - 1 - outLbl) (idxArgs outVD args')
      | .dead => .hlt
      | .splice body => body outVD outLD args'
    | _ => .hlt
  | .ret vs =>
    match plan with
    | .leaf => .ret (idxArgs outVD (flattenArgs (sgpResolveArgs inVD inVE vs)))
    | _ => .hlt
  | .exit f args =>
    match plan with
    | .leaf => .exit f (idxArgs outVD (flattenArgs (sgpResolveArgs inVD inVE args)))
    | _ => .hlt
  | .hlt =>
    match plan with | .leaf => .hlt | _ => .hlt
  | .group (sig := sig) bodies k =>
    match plan with
    | .group .unwrap _ pk =>
      rewriteExprFlat pk inVD inVE (inLD + sig.length)
        (sgpInsertTup inLD inLE (deadTupFlat sig)) outVD outLD k
    | .group (.splice idx) pbs pk =>
      let inLEDead := sgpInsertTup inLD inLE (deadTupFlat sig)
      let ls := rewriteSpliceLabelsFlat idx pbs inVD inVE (inLD + sig.length) inLEDead bodies
      rewriteExprFlat pk inVD inVE (inLD + sig.length) (sgpInsertTup inLD inLE ls) outVD outLD k
    | .group (.filter keep) pbs pk =>
      let keptSig := filterSig keep sig
      let ls := expandKeepFlat keep sig (Tup.levels keptSig outLD)
      let inLD' := inLD + sig.length
      let inLE' := sgpInsertTup inLD inLE ls
      let outLD' := outLD + keptSig.length
      .group (sig := keptSig)
        (rewriteFilteredBlocksFlat keep pbs inVD inVE inLD' inLE' outVD outLD' bodies)
        (rewriteExprFlat pk inVD inVE inLD' inLE' outVD outLD' k)
    | _ => .hlt
termination_by structural plan

/-- Build `Tup (PlanLFlat rs) sig` assigning `.splice` to block `idx` and `.dead` elsewhere. -/
def rewriteSpliceLabelsFlat {rs : List Ty} (idx : Nat) (pbs : SimpPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Tup (PlanLFlat rs) sig
  | [], .nil => ()
  | ts :: sig', .cons b bs =>
    match idx, pbs with
    | 0, .cons pb _ =>
      (.splice fun ovd old args =>
        rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args) inLD inLE ovd old b,
       deadTupFlat sig')
    | idx' + 1, .cons _ pbs' => (.dead, rewriteSpliceLabelsFlat idx' pbs' inVD inVE inLD inLE bs)
    | _, .nil => (.dead, deadTupFlat sig')
termination_by structural pbs

/-- Rewrite only kept blocks matching `true` in `ks` directly on `TBlocks`. -/
def rewriteFilteredBlocksFlat {rs : List Ty} :
    (ks : List Bool) → (pbs : SimpPlanB) →
    (inVD : Nat) → (inVE : Trie ((t : Ty) × Arg K t)) →
    (inLD : Nat) → (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)) →
    (outVD outLD : Nat) → {sig : List (List Ty)} → TBlocks rs sig →
    TBlocks rs (filterSig ks sig)
  | _, _, _, _, _, _, _, _, [], .nil => .nil
  | ks, pbs, inVD, inVE, inLD, inLE, outVD, outLD, ts :: sig', .cons b bs =>
    match ks, pbs with
    | true :: ks', .cons pb pbs' =>
      .cons
        (rewriteExprFlat pb (inVD + ts.length)
          (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
          inLD inLE (outVD + ts.length) outLD b)
        (rewriteFilteredBlocksFlat ks' pbs' inVD inVE inLD inLE outVD outLD bs)
    | false :: ks', .cons _ pbs' =>
      rewriteFilteredBlocksFlat ks' pbs' inVD inVE inLD inLE outVD outLD bs
    | true :: ks', .nil => .cons .hlt (mkHltTBlocks (filterSig ks' sig'))
    | false :: ks', .nil => mkHltTBlocks (filterSig ks' sig')
    | [], _ => .nil
termination_by structural _ pbs => pbs
end

/-- Direct `TFlat` plan-guided simplifier matching `Func.simplifyGroupWithPlan`. -/
def simplifyGroupWithPlanFlat (as : List Ty) {rs : List Ty} (plan : SimpPlan)
    (tf : TFlat rs) : TFlat rs :=
  if validatePlanFlat plan 0 .empty tf then
    rewriteExprFlat plan as.length (sgpInitEnv (fun x _ => .var x) as) 0 .empty
      as.length 0 tf
  else
    tf

/-- Direct `TFlat` linear join-group simplifier. -/
def simplifyGroupPlanFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let (plan, info) := buildPlan 0 tf
  if info.changed then
    simplifyGroupWithPlanFlat as plan tf
  else
    tf

/-- `TFlatFn` wrapper for `simplifyGroupPlanFlat`. -/
def simplifyGroupPlanFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, simplifyGroupPlanFlat f.as f.body⟩

end SgpImpl

open SgpImpl

/-- Apply a precomputed `SimpPlan` to a closed `Func` if it passes linear `validatePlanFlat`. -/
def Func.simplifyGroupWithPlan {as rs : List Ty} (plan : SimpPlan) (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  if validatePlanFlat plan 0 .empty tf then
    denoteFunc (rewriteExprFlat plan as.length (sgpInitEnv (fun x _ => .var x) as) 0 .empty
      as.length 0 tf)
  else
    f

/-- Linear `O(N)` plan-guided join-group simplification on a closed `Func`. -/
def Func.simplifyGroupPlan {as rs : List Ty} (f : Func as rs) : Func as rs :=
  denoteFunc (simplifyGroupPlanFlat as (reifyFunc f))

/-- Named-function wrapper for `Func.simplifyGroupPlan`, preserving metadata. -/
def Fn.simplifyGroupPlan (fn : Fn) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.simplifyGroupPlan fn.body⟩

end LeanQbe.T
