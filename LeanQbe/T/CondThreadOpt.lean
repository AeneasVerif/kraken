module

public import LeanQbe.T.CondThreadOptCross
public import LeanQbe.T.OptFlatBranchShortcircuit

/-!
# Conditional Branch Threading & Known-Condition Elimination (`LeanQbe.T.CondThreadOpt`)
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

attribute [local instance] Val.inhabited

/-! ## Part 2: Constant-Arg Branch Threading & Bool-Param Splitting (`condThreadPass`) -/

namespace CondThreadOpt

/-- Typed member lookup (`Member .bool ts`) from a `Nat` parameter position `p`. -/
def splitMember? : Nat → (ts : List Ty) → Option (Member .bool ts)
  | 0, .bool :: _ => some .here
  | n + 1, _ :: ts => (splitMember? n ts).map .there
  | _, _ => none

/-- Signature obtained by dropping parameter at `m` from `ts`. -/
@[reducible] def eraseMem {α : Type} {u : α} : {ts : List α} → Member u ts → List α
  | _ :: ts, .here => ts
  | t :: _, .there m => t :: eraseMem m

/-- Read element at `m` from `Tup f ts`. -/
def getTupMem {f : Ty → Type} {u : Ty} : {ts : List Ty} → Member u ts → Tup f ts → f u
  | _ :: _, .here, (x, _) => x
  | _ :: _, .there m, (_, xs) => getTupMem m xs

/-- Drop element at `m` from `Tup f ts`. -/
def dropTupMem {f : Ty → Type} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → Tup f ts → Tup f (eraseMem m)
  | _ :: _, .here, (_, xs) => xs
  | _ :: _, .there m, (x, xs) => (x, dropTupMem m xs)

/-- Insert element `v : f u` at `m` into `Tup f (eraseMem m)`. -/
def insertTupMem {f : Ty → Type} {u : Ty} :
    {ts : List Ty} → (m : Member u ts) → f u → Tup f (eraseMem m) → Tup f ts
  | _ :: _, .here, v, xs => (v, xs)
  | _ :: _, .there m, v, xs => (xs.1, insertTupMem m v xs.2)

/-- Per-block action inside a `.group` node. -/
inductive BlockAct : Type
  | keep (keepBlock : Bool) (allowThread : Bool)
  | splitBool (paramIdx : Nat) (keepT keepF keepDisp : Bool) (inlineT inlineF : Bool)
  deriving DecidableEq, Repr

mutual
/-- Structural plan guiding constant-arg branch threading and bool-param block splitting. -/
inductive CTPlan : Type
  | leaf
  | node1 (k : CTPlan)
  | node2 (t e : CTPlan)
  | jump (tryInline : Bool)
  | group (acts : List BlockAct) (bs : CTPlanB) (k : CTPlan)
  deriving DecidableEq, Repr

/-- Block-list companion of `CTPlan`. -/
inductive CTPlanB : Type
  | nil
  | cons (b : CTPlan) (bs : CTPlanB)
  deriving DecidableEq, Repr
end

mutual
/-- True iff `p` performs at least one rewrite (split, drop, or jump threading). -/
def CTPlan.hasChanges : CTPlan → Bool
  | .leaf => false
  | .node1 k => k.hasChanges
  | .node2 t e => t.hasChanges || e.hasChanges
  | .jump tryInline => tryInline
  | .group acts bs k =>
    acts.any (fun | .keep true false => false | _ => true) || bs.hasChanges || k.hasChanges

/-- Block-list companion of `CTPlan.hasChanges`. -/
def CTPlanB.hasChanges : CTPlanB → Bool
  | .nil => false
  | .cons b bs => b.hasChanges || bs.hasChanges
end

/-! ### Phase 1: Untrusted `O(N)` `TFlat` statistics & planner (`buildCTPlan`) -/

/-- Per-block jump summary for a group: `(totalJumps, immBoolCounts)` where `immBoolCounts[p]`
counts `(trueJumps, falseJumps)` for parameter `p`. -/
structure BlkStat : Type where
  total : Nat := 0
  immBools : List (Nat × Nat) := []
  deriving Inhabited

/-- Jump-stat map indexed by label level `lvl`. -/
abbrev StatTrie := Trie BlkStat

/-- Merge two `immBools` lists elementwise. -/
def mergeImmLists : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | xs, [] => xs
  | (t1, f1) :: xs, (t2, f2) :: ys => (t1 + t2, f1 + f2) :: mergeImmLists xs ys

/-- Summarize boolean immediate arguments of a `.jump` operand tuple (up to first 64 params). -/
def jumpImmBools : Nat → {ts : List Ty} → Tup (Arg K) ts → List (Nat × Nat)
  | 0, _, _ => []
  | _, [], _ => []
  | c + 1, .bool :: _, (a, as) =>
    let pair := match a with | .imm true => (1, 0) | .imm false => (0, 1) | .var _ => (0, 0)
    pair :: jumpImmBools c as
  | c + 1, _ :: _, (_, as) =>
    (0, 0) :: jumpImmBools c as

/-- Merge two `StatTrie`s structurally. -/
def mergeStatTrie : StatTrie → StatTrie → StatTrie
  | .empty, t => t
  | t, .empty => t
  | .node v1 e1 o1, .node v2 e2 o2 =>
    let v := match v1, v2 with
      | some s1, some s2 => some ⟨s1.total + s2.total, mergeImmLists s1.immBools s2.immBools⟩
      | some s1, none => some s1
      | none, some s2 => some s2
      | none, none => none
    .node v (mergeStatTrie e1 e2) (mergeStatTrie o1 o2)

/-- Add one jump occurrence `(total := 1, immBools)` at label level `lvl`. -/
def addStat (st : StatTrie) (lvl : Nat) (imms : List (Nat × Nat)) : StatTrie :=
  let s := match st.find? lvl with
    | some old => ⟨old.total + 1, mergeImmLists old.immBools imms⟩
    | none => ⟨1, imms⟩
  st.insert lvl s

-- Per-`.group` precomputed incoming jump statistics mirroring `.group` structure.
mutual
/-- Per-`.group` jump statistics tree mirroring `TFlat`. -/
inductive StatTree : Type
  | leaf
  | node1 (k : StatTree)
  | node2 (t e : StatTree)
  | group (blkStats : List BlkStat) (bs : StatTreeB) (k : StatTree)

/-- Block-list companion of `StatTree`. -/
inductive StatTreeB : Type
  | nil
  | cons (b : StatTree) (bs : StatTreeB)
end

/-- Collect jump statistics for `[nl, nl + len)` from `st`. -/
def readGroupStats (nl : Nat) : Nat → StatTrie → List BlkStat
  | 0, _ => []
  | len + 1, st => st.getD nl {} :: readGroupStats (nl + 1) len st

mutual
/-- Single bottom-up `O(N)` pass collecting per-group incoming jump statistics. -/
def collectStats {rs : List Ty} (nl : Nat) : TFlat rs → StatTree × StatTrie
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    let (sk, st) := collectStats nl k
    (.node1 sk, st)
  | .stackalloc _ _ _ body k =>
    let (sb, _) := collectStats 1 body
    let (sk, st) := collectStats nl k
    (.node2 sb sk, st)
  | .jnz _ t e =>
    let (st1, m1) := collectStats nl t
    let (st2, m2) := collectStats nl e
    (.node2 st1 st2, mergeStatTrie m1 m2)
  | .jump j args =>
    if j < nl then
      let lvl := nl - 1 - j
      (.leaf, addStat .empty lvl (jumpImmBools 64 args))
    else (.leaf, .empty)
  | .ret _ | .exit _ _ | .hlt => (.leaf, .empty)
  | .group (sig := sig) bs k =>
    let nl' := nl + sig.length
    let (sbs, mb) := collectStatsB nl' bs
    let (sk, mk) := collectStats nl' k
    let m := mergeStatTrie mb mk
    let gStats := readGroupStats nl sig.length m
    (.group gStats sbs sk, m)

/-- Block-list companion of `collectStats`. -/
def collectStatsB {rs : List Ty} (nl : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → StatTreeB × StatTrie
  | _, .nil => (.nil, .empty)
  | _, .cons b bs =>
    let (sb, mb) := collectStats nl b
    let (sbs, mbs) := collectStatsB nl bs
    (.cons sb sbs, mergeStatTrie mb mbs)
end

/-- Safe total pure opcodes eligible for constant-arg branch evaluation in `tryThread`. -/
def isThreadSafeOp {sig rs : List Ty} : OpCode sig rs → Bool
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

/-- Bounded AST node count for `TFlat` (returns `none` if `> budget` or contains `.group`). -/
def tflatSmallNoGroup? {rs : List Ty} (budget : Nat) : TFlat rs → Option Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    match budget with
    | 0 => none
    | b + 1 => (tflatSmallNoGroup? b k).map (· + 1)
  | .jnz _ t e =>
    match budget with
    | 0 => none
    | b + 1 => do
      let st ← tflatSmallNoGroup? b t
      let se ← tflatSmallNoGroup? (b - st) e
      pure (1 + st + se)
  | .jump _ _ | .ret _ | .exit _ _ | .hlt =>
    match budget with
    | 0 => none
    | _ + 1 => some 1
  | .group _ _ | .stackalloc _ _ _ _ _ => none

mutual
/-- Check whether `tf` contains a jump targeting label index `targetIdx`. -/
def tflatJumpsTo {rs : List Ty} (targetIdx : Nat) : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k | .stackalloc _ _ _ _ k =>
    tflatJumpsTo targetIdx k
  | .jnz _ t e => tflatJumpsTo targetIdx t || tflatJumpsTo targetIdx e
  | .jump j _ => j == targetIdx
  | .ret _ | .exit _ _ | .hlt => false
  | .group (sig := sig) bs k =>
    tblocksJumpsTo (targetIdx + sig.length) bs || tflatJumpsTo (targetIdx + sig.length) k

/-- Block-list companion of `tflatJumpsTo`. -/
def tblocksJumpsTo {rs : List Ty} (targetIdx : Nat) : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => tflatJumpsTo targetIdx b || tblocksJumpsTo targetIdx bs
end

/-- Evaluator environment for `TFlat` head simulation during Phase 1 oracle planning. -/
abbrev SimEnv := Nat → Option ((t : Ty) × Val t)

/-- Look up an `Arg K t` at de Bruijn index `idx` under `nv` and `SimEnv`. -/
def simArg (env : SimEnv) (nv : Nat) {t : Ty} : Arg K t → Option (Val t)
  | .imm c => some c
  | .var idx =>
    if idx < nv then
      match env (nv - 1 - idx) with
      | some ⟨t', v⟩ => castTy t' t v
      | none => none
    else none

/-- Look up all operands in `Tup (Arg K) ts`. -/
def simArgs (env : SimEnv) (nv : Nat) : {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) => do
    let v ← simArg env nv a
    let vs ← simArgs env nv as
    pure (v, vs)

/-- Extend `SimEnv` with constant `c` at `nv`, or `none` if unknown. -/
def simPush (env : SimEnv) (nv : Nat) (t : Ty) (v? : Option (Val t)) : SimEnv :=
  fun k => if k == nv then v?.map fun v => ⟨t, v⟩ else env k

/-- Extend `SimEnv` with `Tup Val ts` starting at `nv`. -/
def simPushConsts (env : SimEnv) (nv : Nat) : {ts : List Ty} → Option (Tup Val ts) → SimEnv
  | [], _ => env
  | t :: _, some (v, vs) => simPushConsts (simPush env nv t (some v)) (nv + 1) (some vs)
  | t :: ts, none => simPushConsts (simPush env nv t none) (nv + 1) (ts := ts) none

/-- Simulate one `isThreadSafeOp` step in `simCanThread`. -/
def simLetStep (env : SimEnv) (nv : Nat) :
    {sig dts : List Ty} → OpCode sig dts → Tup (Arg K) sig → Option (Tup Val dts)
  | _, _, .copy _, (a, ()) => (simArg env nv a).map fun v => (v, ())
  | _, _, code, args =>
    if isThreadSafeOp code then (simArgs env nv args).bind code.eval? else none

/-- Initialize `SimEnv` from jump operand constants. -/
def simInitEnv (env : SimEnv) (nv : Nat) : {us : List Ty} → Tup (Arg K) us → SimEnv
  | [], () => env
  | u :: _, (a, as) =>
    let v? := match a with | .imm c => some c | .var _ => none
    simInitEnv (simPush env nv u v?) (nv + 1) as

/-- Simulate the head of a `TFlat` block `b` (bound with `ts` params) on incoming jump operands
`jumpArgs`, returning `true` iff `tryThread` can inline it cleanly. -/
def simCanThread {rs : List Ty} (blockSelfIdx : Nat) (ts : List Ty) (b : TFlat rs)
    (jumpArgs : Tup (Arg K) ts) : Bool :=
  let env0 := simInitEnv (fun _ => none) 0 jumpArgs
  let rec go (fuel : Nat) (resolved : Bool) (nv : Nat) (env : SimEnv) : TFlat rs → Bool
    | .let_ (ts := dts) ⟨code, args⟩ k =>
      let checkTail := fun tf =>
        let budget := if resolved then 8 else 3
        (tflatSmallNoGroup? budget tf).isSome && !tflatJumpsTo blockSelfIdx tf
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        match simLetStep env nv code args with
        | some res => go fuel' resolved (nv + dts.length) (simPushConsts env nv (some res)) k
        | none => checkTail (.let_ ⟨code, args⟩ k)
    | .jnz c t e =>
      let checkTail := fun tf =>
        let budget := if resolved then 8 else 3
        (tflatSmallNoGroup? budget tf).isSome && !tflatJumpsTo blockSelfIdx tf
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        match simArg env nv c with
        | some true => go fuel' true nv env t
        | some false => go fuel' true nv env e
        | none => checkTail (.jnz c t e)
    | tf =>
      let budget := if resolved then 8 else 3
      (tflatSmallNoGroup? budget tf).isSome && !tflatJumpsTo blockSelfIdx tf
  go 4 false ts.length env0 b

/-- Block descriptor in the top-down `buildCTPlan` environment. -/
structure BlockOracleInfo (rs : List Ty) where
  ts : List Ty
  body : TFlat rs
  act : BlockAct
  selfIdx : Nat

mutual
/-- Exact AST node count of a `TFlat` expression (including nested `.group` blocks). -/
def ctFlatSize {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    1 + ctFlatSize k
  | .stackalloc _ _ _ body k => 1 + ctFlatSize body + ctFlatSize k
  | .jnz _ t e => 1 + ctFlatSize t + ctFlatSize e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 1
  | .group bs k => 1 + ctBlocksSize bs + ctFlatSize k

/-- Total AST node count across all blocks in a `TBlocks` tuple. -/
def ctBlocksSize {rs : List Ty} : {s : List (List Ty)} → TBlocks rs s → Nat
  | _, .nil => 0
  | _, .cons b bs => ctFlatSize b + ctBlocksSize bs
end

mutual
/-- True iff `tf` contains any `.call` instruction (used to avoid duplicating call sites). -/
def ctHasCall {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k => ctHasCall k
  | .call _ _ _ _ _ | .callTable _ _ _ _ _ | .callInd _ _ _ _ | .stackalloc _ _ _ _ _ => true
  | .jnz _ t e => ctHasCall t || ctHasCall e
  | .group bs k => ctBlocksHasCall bs || ctHasCall k
  | _ => false

/-- Block-list companion of `ctHasCall`. -/
def ctBlocksHasCall {rs : List Ty} : {s : List (List Ty)} → TBlocks rs s → Bool
  | _, .nil => false
  | _, .cons b bs => ctHasCall b || ctBlocksHasCall bs
end

/-- All-`false` reachability mask of length `n` (kernel-friendly `List Bool`). -/
def ctMaskFalse : Nat → List Bool
  | 0 => []
  | n + 1 => false :: ctMaskFalse n

/-- Set entry `idx` in a `List Bool` reachability mask to `true`. -/
def ctMaskSet : Nat → List Bool → List Bool
  | _, [] => []
  | 0, _ :: xs => true :: xs
  | i + 1, x :: xs => x :: ctMaskSet i xs

/-- Elementwise OR of two `List Bool` reachability masks. -/
def ctMaskOr : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x || y) :: ctMaskOr xs ys

mutual
/-- Accumulate into `acc` (length `n`) the blocks `[0..n)` of a `.group` at de Bruijn label
offset `shift` directly jumped to by `tf`. -/
def ctDirectRefs {rs : List Ty} (shift n : Nat) : TFlat rs → List Bool → List Bool
  | .let_ _ k, acc | .roAddr _ k, acc | .fnAddr _ k, acc | .load _ _ k, acc | .store _ _ k, acc
  | .call _ _ _ k _, acc | .callTable _ _ _ _ k, acc | .callInd _ _ _ k, acc
  | .stackalloc _ _ _ _ k, acc =>
    ctDirectRefs shift n k acc
  | .jnz _ t e, acc => ctDirectRefs shift n e (ctDirectRefs shift n t acc)
  | .jump j _, acc =>
    if j ≥ shift && j - shift < n then ctMaskSet (n - 1 - (j - shift)) acc else acc
  | .group (sig := sig) bs k, acc =>
    ctDirectRefs (shift + sig.length) n k (ctDirectRefsB (shift + sig.length) n bs acc)
  | _, acc => acc

/-- Block-list companion of `ctDirectRefs`. -/
def ctDirectRefsB {rs : List Ty} (shift n : Nat) :
    {s : List (List Ty)} → TBlocks rs s → List Bool → List Bool
  | _, .nil, acc => acc
  | _, .cons b bs, acc => ctDirectRefsB shift n bs (ctDirectRefs shift n b acc)
end

/-- Per-block adjacency masks within an `n`-block `.group`. -/
def ctBlocksAdj {rs : List Ty} (n : Nat) : {s : List (List Ty)} → TBlocks rs s → List (List Bool)
  | _, .nil => []
  | _, .cons b bs => ctDirectRefs 0 n b (ctMaskFalse n) :: ctBlocksAdj n bs

/-- One closure step OR-ing adjacency masks for every currently reachable block. -/
def ctCloseStep : List Bool → List (List Bool) → List Bool → List Bool
  | true :: ms, a :: adjs, acc => ctCloseStep ms adjs (ctMaskOr a acc)
  | false :: ms, _ :: adjs, acc => ctCloseStep ms adjs acc
  | _, _, acc => acc

/-- Transitive reachability closure of `cur` under `adjs` (bounded by `fuel`). -/
def ctCloseMask (adjs : List (List Bool)) : Nat → List Bool → List Bool
  | 0, cur => cur
  | fuel + 1, cur =>
    let next := ctCloseStep cur adjs cur
    if next == cur then cur else ctCloseMask adjs fuel next

/-- Total `(size, hasCall)` over blocks of `bs` reachable from BOTH arms (`mT` and `mE`). -/
def ctBlocksSharedCost {rs : List Ty} :
    List Bool → List Bool → {s : List (List Ty)} → TBlocks rs s → Nat × Bool
  | true :: mT, true :: mE, _, .cons b bs =>
    let (restSz, restCall) := ctBlocksSharedCost mT mE bs
    (ctFlatSize b + restSz, ctHasCall b || restCall)
  | _ :: mT, _ :: mE, _, .cons _ bs => ctBlocksSharedCost mT mE bs
  | _, _, _, _ => (0, false)

/-- Peel inner-group and pure `.let_` wrappers to find a head `.jnz (.var idx)` testing a boolean
parameter of the enclosing block with constant callers, budgeting only blocks actually duplicated
across both live split arms (up to `48` call-free nodes when `dynJ == 0`, `16` otherwise, and `0`
duplication cost when only a single constant arm survives).
Returns `(paramIdx, trueArm, falseArm, hadWrapper)`. -/
def findSplitCandidate? {rs : List Ty} (grpBudget : Nat) (ts : List Ty) (st : BlkStat)
    (b : TFlat rs) (depth0 : Nat) (wrapped0 : Bool) :
    Option (Nat × TFlat rs × TFlat rs × Bool) :=
  let rec peel (grpCap depth lblShift : Nat) (wrapped : Bool) :
      TFlat rs → Option (Nat × TFlat rs × TFlat rs × Bool × Nat)
    | .jnz (.var idx) t e =>
      if idx ≥ depth && idx - depth < ts.length then
        let p := ts.length - 1 - (idx - depth)
        match splitMember? p ts with
        | some _ =>
          let (tJ, fJ) := (st.immBools.drop p).headD (0, 0)
          if tJ + fJ > 0 then some (p, t, e, wrapped, lblShift) else none
        | none => none
      else none
    | .group (sig := sig) bs k =>
      let bsz := ctBlocksSize bs
      if bsz ≤ grpCap then peel (grpCap - bsz) depth (lblShift + sig.length) true k
      else none
    | .let_ (ts := dts) _ k =>
      peel grpCap (depth + dts.length) lblShift true k
    | _ => none
  match peel 512 depth0 0 wrapped0 b with
  | none => none
  | some (p, t, e, wrapped, totalShift) =>
    if !wrapped then some (p, t, e, false)
    else
      let (tJ, fJ) := (st.immBools.drop p).headD (0, 0)
      let dynJ := st.total - tJ - fJ
      if (tJ == 0 || fJ == 0) && dynJ == 0 then some (p, t, e, true)
      else
        let rec dupCost (remShift : Nat) : TFlat rs → Nat × Bool
          | .group (sig := sig) bs k =>
            let n := sig.length
            let innerShift := remShift - n
            let (subSz, subCall) := dupCost innerShift k
            if n > 16 then (ctBlocksSize bs + subSz, ctBlocksHasCall bs || subCall)
            else
              let adj := ctBlocksAdj n bs
              let mT := ctCloseMask adj n (ctDirectRefs innerShift n t (ctMaskFalse n))
              let mE := ctCloseMask adj n (ctDirectRefs innerShift n e (ctMaskFalse n))
              let (shSz, shCall) := ctBlocksSharedCost mT mE bs
              (shSz + subSz, shCall || subCall)
          | .let_ _ k => dupCost remShift k
          | _ => (0, false)
        let (shSz, shCall) := dupCost totalShift b
        let budget := if dynJ == 0 && !shCall then max grpBudget 48 else grpBudget
        if shSz ≤ budget then some (p, t, e, true) else none

/-- Decide the `BlockAct` for block `b` (`ts`) given its incoming `BlkStat` and self index.
When `splitOnly = true`, only bool-param splitting and pure `≤ 1`-node forwarding are enabled
(omitting generic `≤ 3`-node single-pred / dynamic-arg inlining). -/
def decideBlockAct {rs : List Ty} (selfIdx : Nat) (ts : List Ty) (b : TFlat rs) (st : BlkStat)
    (splitOnly : Bool := false) : BlockAct :=
  if st.total == 0 then .keep false false
  else
    let selfRec := tflatJumpsTo selfIdx b
    let isPureRet := match b with | .ret _ => true | _ => false
    if !selfRec && (((!isPureRet || st.total ≤ 1) && (tflatSmallNoGroup? 1 b).isSome) ||
        (!splitOnly && st.total ≤ 1 && (tflatSmallNoGroup? 3 b).isSome)) then
      .keep false true
    else
      match findSplitCandidate? 16 ts st b 0 false with
      | some (p, t, e, wrapped) =>
        let (tJ, fJ) := (st.immBools.drop p).headD (0, 0)
        let dynJ := st.total - tJ - fJ
        let inlT := !wrapped && (tflatSmallNoGroup? 8 t).isSome && !tflatJumpsTo selfIdx t
        let inlF := !wrapped && (tflatSmallNoGroup? 8 e).isSome && !tflatJumpsTo selfIdx e
        let keepT := (!inlT && tJ > 0) || dynJ > 0
        let keepF := (!inlF && fJ > 0) || dynJ > 0
        let keepDisp := dynJ ≥ 2
        .splitBool p keepT keepF keepDisp inlT inlF
      | none =>
        let hasGroupHead := match b with | .group _ _ => true | _ => false
        .keep true (st.total > 0 && !hasGroupHead && !splitOnly && !(isPureRet && st.total ≥ 2))

/-- Build `List BlockAct × List (Option (BlockOracleInfo rs))` for all blocks in a `.group`. -/
def decideGroupActs {rs : List Ty} (len : Nat) :
    Nat → {sig : List (List Ty)} → TBlocks rs sig → List BlkStat → (splitOnly : Bool) →
    List BlockAct × List (Option (BlockOracleInfo rs))
  | _, _, .nil, _, _ => ([], [])
  | idx, ts :: _, .cons b bs, stats, splitOnly =>
    let st := stats.headD {}
    let selfIdx := len - 1 - idx
    let act := decideBlockAct selfIdx ts b st splitOnly
    let info : Option (BlockOracleInfo rs) :=
      match act with
      | .keep _ false => none
      | _ => some ⟨ts, b, act, selfIdx⟩
    let (acts, infos) := decideGroupActs len (idx + 1) bs stats.tail splitOnly
    (act :: acts, info :: infos)

mutual
/-- Top-down `O(N)` planner over `TFlat` + `StatTree`, tracking enclosing `BlockOracleInfo`s
(newest label first, matching de Bruijn label index `0`). -/
def buildCTPlan {rs : List Ty} (env : List (Option (BlockOracleInfo rs))) :
    TFlat rs → StatTree → (splitOnly : Bool := false) → CTPlan
  | .let_ _ k, .node1 sk, s | .roAddr _ k, .node1 sk, s | .fnAddr _ k, .node1 sk, s
  | .load _ _ k, .node1 sk, s | .store _ _ k, .node1 sk, s | .call _ _ _ k _, .node1 sk, s
  | .callTable _ _ _ _ k, .node1 sk, s | .callInd _ _ _ k, .node1 sk, s =>
    .node1 (buildCTPlan env k sk s)
  | .jnz _ t e, .node2 st se, s => .node2 (buildCTPlan env t st s) (buildCTPlan env e se s)
  | .stackalloc _ _ _ body k, .node2 sb sk, s =>
    .node2 (buildCTPlan [none] body sb s) (buildCTPlan env k sk s)
  | .jump (ts := ts) j args, .leaf, _ =>
    match (env.drop j).headD none with
    | some info =>
      if h : info.ts = ts then
        let args' : Tup (Arg K) info.ts := h ▸ args
        match info.act with
        | .keep _ false => .jump false
        | .keep _ true => .jump (simCanThread info.selfIdx info.ts info.body args')
        | .splitBool p _ _ _ inlT inlF =>
          match splitMember? p info.ts with
          | some m =>
            match getTupMem m args' with
            | .imm true => .jump inlT
            | .imm false => .jump inlF
            | .var _ => .jump false
          | none => .jump false
      else .jump false
    | none => .jump false
  | .group (sig := sig) bs k, .group blkStats sbs sk, splitOnly =>
    let (acts, newInfos) := decideGroupActs sig.length 0 bs blkStats splitOnly
    let env' := newInfos.reverse ++ env
    .group acts (buildCTPlanB env' bs sbs splitOnly) (buildCTPlan env' k sk splitOnly)
  | _, _, _ => .leaf

/-- Block-list companion of `buildCTPlan`. -/
def buildCTPlanB {rs : List Ty} (env : List (Option (BlockOracleInfo rs))) :
    {sig : List (List Ty)} → TBlocks rs sig → StatTreeB → (splitOnly : Bool := false) → CTPlanB
  | _, .nil, .nil, _ => .nil
  | _, .cons b bs, .cons sb sbs, splitOnly =>
    .cons (buildCTPlan env b sb splitOnly) (buildCTPlanB env bs sbs splitOnly)
  | _, _, _, _ => .nil
end

/-! ### Phase 2: Verified PHOAS validator (`validateCTPlan`) and rewriter (`rewriteCTAux`) -/

/-- Right-associated transformed signature for one `.splitBool` block. -/
@[reducible] def splitSig (keepDisp keepT keepF : Bool) (ts ts' : List Ty) : List (List Ty) :=
  (if keepDisp then [ts] else []) ++
    ((if keepT then [ts'] else []) ++ ((if keepF then [ts'] else []) ++ []))

/-- Transformed signature for one `.splitBool` block indexed directly by `splitMember? p ts`. -/
@[reducible] def splitMemberSig (ts : List Ty) (keepT keepF keepDisp : Bool) :
    Option (Member .bool ts) → List (List Ty)
  | some m => splitSig keepDisp keepT keepF ts (eraseMem m)
  | none => [ts]

/-- Compute the transformed `.group` signature for one block given its `BlockAct`. -/
@[reducible] def actSig (ts : List Ty) : BlockAct → List (List Ty)
  | .keep true _ => [ts]
  | .keep false _ => []
  | .splitBool p keepT keepF keepDisp _ _ =>
    splitMemberSig ts keepT keepF keepDisp (splitMember? p ts)

/-- Compute the transformed `.group` signature from `acts : List BlockAct` and `sig`. -/
@[reducible] def threadSig : List BlockAct → List (List Ty) → List (List Ty)
  | _, [] => []
  | [], ts :: sig => ts :: threadSig [] sig
  | a :: acts, ts :: sig => actSig ts a ++ threadSig acts sig

/-- Target label representation for `rewriteCTAux` (without inlining). -/
inductive CTTarget (V : Ty → Type) (L : List Ty → Type) : List Ty → Type
  | keep {ts : List Ty} (l : L ts) : CTTarget V L ts
  | dead {ts : List Ty} : CTTarget V L ts
  | split {ts : List Ty} (m : Member .bool ts)
      (lT? : Option (L (eraseMem m)))
      (lF? : Option (L (eraseMem m)))
      (lD? : Option (L ts)) : CTTarget V L ts

/-- Full label representation for `rewriteCTAux`: target + optional bounded head-threading. -/
structure CTLabel (V : Ty → Type) (L : List Ty → Type) (rs : List Ty) (ts : List Ty) where
  target : CTTarget V L ts
  inline? : Tup (Arg (CTOptV V)) ts → Option (Expr V L rs)

/-- Build a label with `inline? := fun _ => none`. -/
def CTLabel.noInline {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (t : CTTarget V L ts) : CTLabel V L rs ts :=
  ⟨t, fun _ => none⟩

/-- True iff `t` can safely emit a jump/branch for operand tuple `args` without hitting `.hlt`. -/
def CTTarget.canEmit {W : Ty → Type} {V : Ty → Type} {L : List Ty → Type} {ts : List Ty}
    (args : Tup (Arg W) ts) : CTTarget V L ts → Bool
  | .keep _ => true
  | .dead => false
  | .split m lT? lF? lD? =>
    match getTupMem m args with
    | .imm true => lT?.isSome
    | .imm false => lF?.isSome
    | .var _ => lD?.isSome || (lT?.isSome && lF?.isSome)

/-- Emit a jump/branch for a validated `CTTarget` (falling back to `.hlt` only if `canEmit` is false
or an abstract `.var none` leaks). -/
def CTTarget.emit {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (args : Tup (Arg (CTOptV V)) ts) : CTTarget V L ts → Expr V L rs
  | .keep l => match toRealArgs? args with | some ra => .jump l ra | none => .hlt
  | .dead => .hlt
  | .split m lT? lF? lD? =>
    match getTupMem m args with
    | .imm true =>
      match lT?, toRealArgs? (dropTupMem m args) with
      | some lT, some ra => .jump lT ra
      | _, _ => .hlt
    | .imm false =>
      match lF?, toRealArgs? (dropTupMem m args) with
      | some lF, some ra => .jump lF ra
      | _, _ => .hlt
    | .var (some v) =>
      match lD? with
      | some lD => match toRealArgs? args with | some ra => .jump lD ra | none => .hlt
      | none =>
        match lT?, lF?, toRealArgs? (dropTupMem m args) with
        | some lT, some lF, some ra => .jnz (.var v) (.jump lT ra) (.jump lF ra)
        | _, _, _ => .hlt
    | .var none => .hlt

/-- Emit a `.jump` through a `CTLabel` (trying `inline?` when `tryInline = true`). -/
def CTLabel.emitJump {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (tryInline : Bool) (j : CTLabel V L rs ts) (args : Tup (Arg (CTOptV V)) ts) : Expr V L rs :=
  if tryInline then
    match j.inline? args with
    | some e => e
    | none => j.target.emit args
  else
    j.target.emit args

/-- Tuple of immediate constants from `Tup Val ts`. -/
def immsTup {V : Ty → Type} : {ts : List Ty} → Tup Val ts → Tup (Arg V) ts
  | [], () => ()
  | _ :: _, (c, cs) => (.imm c, immsTup cs)

/-- Single shared helper evaluating `.copy` and constant `isThreadSafeOp` operations over
flattened operands `Tup (Arg V) sig`. -/
def evalThreadLet? {V : Ty → Type} :
    {sig dts : List Ty} → OpCode sig dts → Tup (Arg V) sig → Option (Tup (Arg V) dts)
  | _, _, .copy _, (a, ()) => some (a, ())
  | _, _, code, args =>
    if isThreadSafeOp code then ((tupImms? args).bind code.eval?).map immsTup else none

/-- Step-by-step constant/copy reduction of the head of an expression along `p : CTPlan`,
returning `(resolvedBranch?, p', e')` when at most `fuel` head steps finish. -/
def peelThreadHead {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → Bool → CTPlan → Expr (Arg (CTOptV V)) (CTLabel V L rs) rs →
    Bool × CTPlan × Expr (Arg (CTOptV V)) (CTLabel V L rs) rs
  | 0, res, p, e => (res, p, e)
  | fuel + 1, res, .node1 pk, .let_ ⟨code, args⟩ k =>
    match evalThreadLet? code (flattenArgs args) with
    | some out => peelThreadHead fuel res pk (k out)
    | none => (res, .node1 pk, .let_ ⟨code, args⟩ k)
  | fuel + 1, res, .node2 pt pe, .jnz c t e =>
    match flattenArg c with
    | .imm true => peelThreadHead fuel true pt t
    | .imm false => peelThreadHead fuel true pe e
    | .var _ => (res, .node2 pt pe, .jnz c t e)
  | _, res, p, e => (res, p, e)

/-- Validate a `.group`-free inline snippet against `plan` within AST budget `budget`, ensuring
every reachable `.jump` has `j.target.canEmit args' = true` or `(j.inline? args').isSome = true`,
binding runtime results to abstract `.var none` so branch validation never speculates defaults. -/
def validateInline {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → CTPlan → Expr (Arg (CTOptV V)) (CTLabel V L rs) rs → Option Nat
  | 0, _, _ => none
  | b + 1, .node1 pk, .let_ (ts := dts) ⟨code, args⟩ k =>
    match evalThreadLet? code (flattenArgs args) with
    | some out => validateInline (b + 1) pk (k out)
    | none => (validateInline b pk (k (noneArgTup dts))).map (· + 1)
  | b + 1, .node1 pk, .roAddr _ k
  | b + 1, .node1 pk, .fnAddr _ k
  | b + 1, .node1 pk, .load _ _ k =>
    (validateInline b pk (k (.var none))).map (· + 1)
  | b + 1, .node1 pk, .store _ _ k =>
    (validateInline b pk k).map (· + 1)
  | b + 1, .node1 pk, .call _ (bs := bs) _ k _
  | b + 1, .node1 pk, .callTable _ (bs := bs) _ _ k
  | b + 1, .node1 pk, .callInd (bs := bs) _ _ k =>
    (validateInline b pk (k (noneArgTup bs))).map (· + 1)
  | b + 1, .node2 pt pe, .jnz c t e =>
    match flattenArg c with
    | .imm true => validateInline (b + 1) pt t
    | .imm false => validateInline (b + 1) pe e
    | .var _ => do
      let st ← validateInline b pt t
      let se ← validateInline (b - st) pe e
      pure (1 + st + se)
  | _ + 1, .jump _, .jump j args =>
    let args' := flattenArgs args
    if j.target.canEmit args' || (j.inline? args').isSome then some 1 else none
  | _ + 1, .leaf, .ret _ | _ + 1, .leaf, .exit _ _ | _ + 1, .leaf, .hlt => some 1
  | _, _, _ => none

/-- Non-`.group` single-pass rewriter used exclusively inside validated inline snippets. -/
def rewriteCTInline {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    CTPlan → Expr (Arg (CTOptV V)) (CTLabel V L rs) rs → Expr V L rs
  | .node1 pk, .let_ ⟨code, args⟩ k =>
    let args' := flattenArgs args
    match evalThreadLet? code args' with
    | some out => rewriteCTInline pk (k out)
    | none =>
      match toRealArgs? args' with
      | some rargs => .let_ ⟨code, rargs⟩ fun xs => rewriteCTInline pk (k (toOptArgTup xs))
      | none => .hlt
  | .node1 pk, .roAddr sym k =>
    .roAddr sym fun p => rewriteCTInline pk (k (.var (some p)))
  | .node1 pk, .fnAddr sym k =>
    .fnAddr sym fun p => rewriteCTInline pk (k (.var (some p)))
  | .node1 pk, .load t a k =>
    match toRealArg? (flattenArg a) with
    | some ra => .load t ra fun v => rewriteCTInline pk (k (.var (some v)))
    | none => .hlt
  | .node1 pk, .store v a k =>
    match toRealArg? (flattenArg v), toRealArg? (flattenArg a) with
    | some rv, some ra => .store rv ra (rewriteCTInline pk k)
    | _, _ => .hlt
  | .node1 pk, .call f (hint := h) args k =>
    match toRealArgs? (flattenArgs args) with
    | some rargs =>
      .call f (hint := h) rargs fun xs => rewriteCTInline pk (k (toOptArgTup xs))
    | none => .hlt
  | .node1 pk, .callTable tbl idx args k =>
    match toRealArg? (flattenArg idx), toRealArgs? (flattenArgs args) with
    | some ridx, some rargs =>
      .callTable tbl ridx rargs fun xs => rewriteCTInline pk (k (toOptArgTup xs))
    | _, _ => .hlt
  | .node1 pk, .callInd fn args k =>
    match toRealArg? (flattenArg fn), toRealArgs? (flattenArgs args) with
    | some rfn, some rargs =>
      .callInd rfn rargs fun xs => rewriteCTInline pk (k (toOptArgTup xs))
    | _, _ => .hlt
  | .node2 pt pe, .jnz c t e =>
    match flattenArg c with
    | .imm true => rewriteCTInline pt t
    | .imm false => rewriteCTInline pe e
    | .var (some v) => .jnz (.var v) (rewriteCTInline pt t) (rewriteCTInline pe e)
    | .var none => .hlt
  | .jump _, .jump j args =>
    let args' := flattenArgs args
    if j.target.canEmit args' then j.target.emit args'
    else match j.inline? args' with | some e => e | none => .hlt
  | .leaf, .ret vs =>
    match toRealArgs? (flattenArgs vs) with | some rvs => .ret rvs | none => .hlt
  | .leaf, .exit f args =>
    match toRealArgs? (flattenArgs args) with | some rargs => .exit f rargs | none => .hlt
  | .leaf, .hlt => .hlt
  | _, _ => .hlt

/-- Try attaching a depth-1 inline closure onto `l` using `pb` and block function `b`. -/
def tryMakeInlineLabel {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (act : BlockAct) (pb : CTPlan)
    (b : Tup (Arg (CTOptV V)) ts → Expr (Arg (CTOptV V)) (CTLabel V L rs) rs)
    (l : CTLabel V L rs ts) : CTLabel V L rs ts :=
  match act with
  | .keep _ false => l
  | .keep _ true =>
    ⟨l.target, fun args =>
      let (res, p', e') := peelThreadHead 4 false pb (b args)
      let budget := if res then 8 else 3
      if (validateInline budget p' e').isSome then
        some (rewriteCTInline p' e')
      else none⟩
  | .splitBool _ _ _ _ inlT inlF =>
    if inlT || inlF then
      ⟨l.target, fun args =>
        let (res, p', e') := peelThreadHead 4 false pb (b args)
        if res && (validateInline 8 p' e').isSome then
          some (rewriteCTInline p' e')
        else none⟩
    else l

/-- Attach bounded head-inlining closures `inline?` onto `lsNoInl`. -/
def attachInlines {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (acts : List BlockAct) → (pbs : CTPlanB) → {sig : List (List Ty)} →
    Blocks (Arg (CTOptV V)) (CTLabel V L rs) rs sig → Tup (CTLabel V L rs) sig →
    Tup (CTLabel V L rs) sig
  | _, _, [], .nil, () => ()
  | a :: acts, .cons pb pbs, _ :: _, .cons b bs, (l, ls) =>
    (tryMakeInlineLabel a pb b l, attachInlines acts pbs bs ls)
  | _, _, _ :: _, .cons _ bs, (l, ls) =>
    (l, attachInlines [] .nil bs ls)

/-- Slice `Tup L (as ++ bs)` into `(headTargets, tailLabels)`. -/
def splitLabelTup {L : List Ty → Type} : (as bs : List (List Ty)) → Tup L (as ++ bs) →
    Tup L as × Tup L bs
  | [], _, js => ((), js)
  | _ :: _, _, (j, js) =>
    let (hs, ts) := splitLabelTup _ _ js
    ((j, hs), ts)

/-- Extract an optional label from a conditional singleton head of `Tup L`. -/
def splitOptLabel {L : List Ty → Type} {ts : List Ty} :
    (b : Bool) → {rest : List (List Ty)} → Tup L ((if b then [ts] else []) ++ rest) →
    Option (L ts) × Tup L rest
  | true, _, (l, rest) => (some l, rest)
  | false, _, rest => (none, rest)

/-- Helper for `mkActTarget` indexed directly on `splitMember? p ts`, avoiding dependent casts. -/
def mkSplitTarget {V : Ty → Type} {L : List Ty → Type} (ts : List Ty)
    (keepT keepF keepDisp : Bool) :
    (sp : Option (Member .bool ts)) → Tup L (splitMemberSig ts keepT keepF keepDisp sp) →
    CTTarget V L ts
  | none, (l, ()) => .keep l
  | some m, js =>
    let (lD?, tfPart) := splitOptLabel keepDisp js
    let (lT?, fPart) := splitOptLabel keepT tfPart
    let (lF?, _) := splitOptLabel keepF fPart
    .split m lT? lF? lD?

/-- Build `CTTarget`s for one block given `act` and its allocated labels `Tup L (actSig ts act)`. -/
def mkActTarget {V : Ty → Type} {L : List Ty → Type} (ts : List Ty) :
    (act : BlockAct) → Tup L (actSig ts act) → CTTarget V L ts
  | .keep true _, (l, ()) => .keep l
  | .keep false _, () => .dead
  | .splitBool p keepT keepF keepDisp _ _, js =>
    mkSplitTarget ts keepT keepF keepDisp (splitMember? p ts) js

/-- Build `Tup (CTLabel V L rs) sig` without `inline?` (`tryInline = false`). -/
def buildTargets {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (acts : List BlockAct) → (sig : List (List Ty)) → Tup L (threadSig acts sig) →
    Tup (CTLabel V L rs) sig
  | _, [], () => ()
  | [], _ :: sig, (j, js) => (CTLabel.noInline (.keep j), buildTargets [] sig js)
  | a :: acts, ts :: sig, js =>
    let (headJs, tailJs) := splitLabelTup (actSig ts a) (threadSig acts sig) js
    (CTLabel.noInline (mkActTarget ts a headJs), buildTargets acts sig tailJs)

/-- Concatenate two `Blocks` lists. -/
def blocksAppend {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {s₁ s₂ : List (List Ty)} → Blocks V L rs s₁ → Blocks V L rs s₂ → Blocks V L rs (s₁ ++ s₂)
  | [], _, .nil, bs₂ => bs₂
  | _ :: _, _, .cons b bs₁, bs₂ => .cons b (blocksAppend bs₁ bs₂)

/-- Prepend a block conditionally, avoiding dependent list casts. -/
def condConsBlock {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (b : Bool) (blk : Unit → Tup V ts → Expr V L rs) {rest : List (List Ty)}
    (tl : Blocks V L rs rest) : Blocks V L rs ((if b then [ts] else []) ++ rest) :=
  match b with
  | true => .cons (blk ()) tl
  | false => tl

/-- Fallback `.hlt` blocks for mismatched plan branches rejected by `validateCTPlan`. -/
def mkHltBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (sig : List (List Ty)) → Blocks V L rs sig
  | [] => .nil
  | _ :: sig => .cons (fun _ => .hlt) (mkHltBlocks sig)

/-- Assemble transformed blocks for a `.splitBool` block (dispatcher, true-arm, false-arm). -/
def mkSplitBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (m : Member .bool ts) (keepDisp keepT keepF : Bool) (lbl : CTLabel V L rs ts)
    (rwT : Tup V (eraseMem m) → Expr V L rs)
    (rwF : Tup V (eraseMem m) → Expr V L rs) :
    Blocks V L rs (splitSig keepDisp keepT keepF ts (eraseMem m)) :=
  condConsBlock keepDisp (fun () xs =>
    match lbl.target with
    | .split m' (some lT) (some lF) _ =>
      let args' := dropTupMem m' (toArgTup xs)
      .jnz (.var (getTupMem m' xs)) (.jump lT args') (.jump lF args')
    | _ => .hlt)
    (condConsBlock keepT (fun () => rwT)
      (condConsBlock keepF (fun () => rwF) .nil))

/-- Helper for `rewriteCTBlocks` indexed on `splitMember? p ts`, avoiding dependent casts. -/
def mkSplitCurBlocks {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (keepT keepF keepDisp : Bool) (l : CTLabel V L rs ts)
    (rwId : Tup V ts → Expr V L rs)
    (rwSplit : (m : Member .bool ts) → Bool → Tup V (eraseMem m) → Expr V L rs) :
    (sp : Option (Member .bool ts)) →
    Blocks V L rs (splitMemberSig ts keepT keepF keepDisp sp)
  | none => .cons rwId .nil
  | some m => mkSplitBlocks m keepDisp keepT keepF l (rwSplit m true) (rwSplit m false)

mutual
/-- Emit all transformed blocks of a `.group`, structurally recursive on `pbs`. -/
def rewriteCTBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (acts : List BlockAct) → (pbs : CTPlanB) → {sig : List (List Ty)} →
    Blocks (Arg (CTOptV V)) (CTLabel V L rs) rs sig → Tup (CTLabel V L rs) sig →
    Blocks V L rs (threadSig acts sig)
  | acts, _, [], .nil, () => mkHltBlocks (threadSig acts [])
  | [], _, ts :: sig, .cons _ _, _ => mkHltBlocks (threadSig [] (ts :: sig))
  | a :: acts, .nil, ts :: sig, .cons _ _, _ => mkHltBlocks (threadSig (a :: acts) (ts :: sig))
  | a :: acts, .cons pb pbs, ts :: _, .cons b bs, (l, ls) =>
    let cur : Blocks V L rs (actSig ts a) := match a with
      | .keep true _ =>
        .cons (fun xs => rewriteCTAux pb (b (toOptArgTup xs))) .nil
      | .keep false _ => .nil
      | .splitBool p keepT keepF keepDisp _ _ =>
        mkSplitCurBlocks keepT keepF keepDisp l
          (fun xs => rewriteCTAux pb (b (toOptArgTup xs)))
          (fun m bVal xs => rewriteCTAux pb (b (insertTupMem m (.imm bVal) (toOptArgTup xs))))
          (splitMember? p ts)
    blocksAppend cur (rewriteCTBlocks acts pbs bs ls)

/-- Core verified single-pass PHOAS rewriter (`rewriteCTAux`), structurally recursive. -/
def rewriteCTAux {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    CTPlan → Expr (Arg (CTOptV V)) (CTLabel V L rs) rs → Expr V L rs
  | .node1 pk, .let_ ⟨code, args⟩ k =>
    let args' := flattenArgs args
    match evalThreadLet? code args' with
    | some out => rewriteCTAux pk (k out)
    | none =>
      match toRealArgs? args' with
      | some rargs => .let_ ⟨code, rargs⟩ fun xs => rewriteCTAux pk (k (toOptArgTup xs))
      | none => .hlt
  | .node1 pk, .roAddr sym k =>
    .roAddr sym fun p => rewriteCTAux pk (k (.var (some p)))
  | .node1 pk, .fnAddr sym k =>
    .fnAddr sym fun p => rewriteCTAux pk (k (.var (some p)))
  | .node1 pk, .load t a k =>
    match toRealArg? (flattenArg a) with
    | some ra => .load t ra fun v => rewriteCTAux pk (k (.var (some v)))
    | none => .hlt
  | .node1 pk, .store v a k =>
    match toRealArg? (flattenArg v), toRealArg? (flattenArg a) with
    | some rv, some ra => .store rv ra (rewriteCTAux pk k)
    | _, _ => .hlt
  | .node1 pk, .call f (hint := h) args k =>
    match toRealArgs? (flattenArgs args) with
    | some rargs => .call f (hint := h) rargs fun xs => rewriteCTAux pk (k (toOptArgTup xs))
    | none => .hlt
  | .node1 pk, .callTable tbl idx args k =>
    match toRealArg? (flattenArg idx), toRealArgs? (flattenArgs args) with
    | some ridx, some rargs =>
      .callTable tbl ridx rargs fun xs => rewriteCTAux pk (k (toOptArgTup xs))
    | _, _ => .hlt
  | .node1 pk, .callInd fn args k =>
    match toRealArg? (flattenArg fn), toRealArgs? (flattenArgs args) with
    | some rfn, some rargs =>
      .callInd rfn rargs fun xs => rewriteCTAux pk (k (toOptArgTup xs))
    | _, _ => .hlt
  | .node2 pb pk, .stackalloc size align body k =>
    .stackalloc size align
      (fun p d => rewriteCTAux pb (body (.var (some p)) (CTLabel.noInline (.keep d))))
      (fun xs => rewriteCTAux pk (k (toOptArgTup xs)))
  | .node2 pt pe, .jnz c t e =>
    match flattenArg c with
    | .imm true => rewriteCTAux pt t
    | .imm false => rewriteCTAux pe e
    | .var (some v) => .jnz (.var v) (rewriteCTAux pt t) (rewriteCTAux pe e)
    | .var none => .hlt
  | .jump tryInl, .jump j args =>
    j.emitJump tryInl (flattenArgs args)
  | .leaf, .ret vs =>
    match toRealArgs? (flattenArgs vs) with | some rvs => .ret rvs | none => .hlt
  | .leaf, .exit f args =>
    match toRealArgs? (flattenArgs args) with | some rargs => .exit f rargs | none => .hlt
  | .leaf, .hlt => .hlt
  | .group acts pbs pk, .group (sig := sig) bodies k =>
    .group (sig := threadSig acts sig)
      (fun Js =>
        let lsNoInl := buildTargets acts sig Js
        let lsBody := attachInlines acts pbs (bodies lsNoInl) lsNoInl
        rewriteCTBlocks acts pbs (bodies lsBody) lsNoInl)
      (fun Js =>
        let lsNoInl := buildTargets acts sig Js
        let lsBody := attachInlines acts pbs (bodies lsNoInl) lsNoInl
        rewriteCTAux pk (k lsBody))
  | _, _ => .hlt
end

/-! ### Structural plan validator (`validateCTPlan`) -/

/-- Dummy label token for `validateCTPlan`. -/
abbrev ValidL (rs : List Ty) := CTLabel UnitV (fun _ => Unit) rs

/-- Build `ValidL` targets for `validateCTPlan` matching `actSig` / `threadSig`. -/
def validTargets {rs : List Ty} :
    (acts : List BlockAct) → (sig : List (List Ty)) → Tup (ValidL rs) sig
  | _, [] => ()
  | [], _ :: sig => (CTLabel.noInline (.keep ()), validTargets [] sig)
  | a :: acts, ts :: sig =>
    let tgt : CTTarget UnitV (fun _ => Unit) ts := match a with
      | .keep true _ => .keep ()
      | .keep false _ => .dead
      | .splitBool p keepT keepF keepDisp _ _ =>
        match splitMember? p ts with
        | none => .keep ()
        | some m =>
          .split m (if keepT then some () else none) (if keepF then some () else none)
            (if keepDisp then some () else none)
    (CTLabel.noInline tgt, validTargets acts sig)

/-- Check block action invariant (`keepDisp = true → keepT && keepF`). -/
def validateAct (ts : List Ty) : BlockAct → Bool
  | .keep _ _ => true
  | .splitBool p keepT keepF keepDisp _ _ =>
    match splitMember? p ts with
    | some _ => !keepDisp || (keepT && keepF)
    | none => true

mutual
/-- Validate `CTPlan` structurally and check that every reachable jump is valid (`canEmit` or
self-validated `inline?`). -/
def validateCTPlan {rs : List Ty} :
    CTPlan → Expr (Arg (CTOptV UnitV)) (ValidL rs) rs → Bool
  | .node1 pk, .let_ (ts := dts) ⟨code, args⟩ k =>
    match evalThreadLet? code (flattenArgs args) with
    | some out => validateCTPlan pk (k out)
    | none => validateCTPlan pk (k (toOptArgTup (Tup.units dts)))
  | .node1 pk, .roAddr _ k
  | .node1 pk, .fnAddr _ k
  | .node1 pk, .load _ _ k => validateCTPlan pk (k (.var (some ())))
  | .node1 pk, .store _ _ k => validateCTPlan pk k
  | .node1 pk, .call _ (bs := bs) _ k _
  | .node1 pk, .callTable _ (bs := bs) _ _ k
  | .node1 pk, .callInd (bs := bs) _ _ k =>
    validateCTPlan pk (k (toOptArgTup (Tup.units bs)))
  | .node2 pb pk, .stackalloc _ _ (ts := ts) body k =>
    validateCTPlan pb (body (.var (some ())) (CTLabel.noInline (.keep ()))) &&
    validateCTPlan pk (k (toOptArgTup (Tup.units ts)))
  | .node2 pt pe, .jnz c t e =>
    match flattenArg c with
    | .imm true => validateCTPlan pt t
    | .imm false => validateCTPlan pe e
    | .var _ => validateCTPlan pt t && validateCTPlan pe e
  | .jump tryInl, .jump j args =>
    let args' := flattenArgs args
    if tryInl then
      match j.inline? args' with
      | some _ => true
      | none => j.target.canEmit args'
    else
      j.target.canEmit args'
  | .leaf, .ret _ | .leaf, .exit _ _ | .leaf, .hlt => true
  | .group acts pbs pk, .group (sig := sig) bodies k =>
    let lsNoInl := validTargets acts sig
    let lsBody := attachInlines acts pbs (bodies lsNoInl) lsNoInl
    validateCTBlocks acts pbs (bodies lsBody) &&
    validateCTPlan pk (k lsBody)
  | _, _ => false

/-- Validate block branches under `pbs` matching `emitActBlocks`. -/
def validateCTBlocks {rs : List Ty} :
    (acts : List BlockAct) → (pbs : CTPlanB) → {sig : List (List Ty)} →
    Blocks (Arg (CTOptV UnitV)) (ValidL rs) rs sig → Bool
  | [], .nil, [], .nil => true
  | a :: acts, .cons pb pbs, ts :: _, .cons b bs =>
    let bodyOk := match a with
      | .keep true _ => validateCTPlan pb (b (toOptArgTup (Tup.units ts)))
      | .keep false _ => true
      | .splitBool p keepT keepF _ _ _ =>
        match splitMember? p ts with
        | none => validateCTPlan pb (b (toOptArgTup (Tup.units ts)))
        | some m =>
          let argsBase := toOptArgTup (Tup.units (eraseMem m))
          (!keepT || validateCTPlan pb (b (insertTupMem m (.imm true) argsBase))) &&
          (!keepF || validateCTPlan pb (b (insertTupMem m (.imm false) argsBase)))
    validateAct ts a && bodyOk && validateCTBlocks acts pbs bs
  | _, _, _, _ => false
end

end CondThreadOpt

open CondThreadOpt in
/-- Apply a precomputed `CTPlan` to a closed `Func` if it passes linear `validateCTPlan`. -/
def Func.condThreadWithPlan {as rs : List Ty} (plan : CTPlan) (f : Func as rs) : Func as rs :=
  if validateCTPlan plan (f (Arg (CTOptV UnitV)) (ValidL rs) (toOptArgTup (Tup.units as))) then
    fun V L xs => rewriteCTAux plan (f (Arg (CTOptV V)) (CTLabel V L rs) (toOptArgTup xs))
  else
    f

open CondThreadOpt in
/-- Single `O(N)` pass of constant-arg branch threading and bool-param block splitting on a
closed `Func` (`splitOnly = true` disables generic `≤ 3`-node single-pred inlining). -/
def Func.condThreadPassOnce {as rs : List Ty} (splitOnly : Bool := false)
    (f : Func as rs) : Func as rs × Bool :=
  let tf := reifyFunc f
  let (st, _) := collectStats 0 tf
  let plan := buildCTPlan [] tf st splitOnly
  if plan.hasChanges then
    (Func.boolShortcircuit (Func.condThreadWithPlan plan (denoteFunc tf)), true)
  else (denoteFunc (OptFlatBranch.boolShortcircuitFlat tf), false)

open CondThreadOpt in
/-- Bounded two-iteration constant-arg branch threading and bool-param block splitting on a
closed `Func`. Pass 1 runs full threading; if changes occur, pass 2 runs a split/forwarding
cleanup pass so newly exposed inner forwarders and cascaded splits thread cleanly. -/
def Func.condThreadPass {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let (f1, ch1) := Func.condThreadPassOnce false f
  if ch1 then (Func.condThreadPassOnce true f1).1 else f1

/-- Combined conditional branch threading and dominating known-condition elimination on `Func`. -/
def Func.condThreadOpt {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.condThreadPass (Func.pathCondOpt f)

/-- Named-function wrapper for `Func.condThreadOpt`. -/
def Fn.condThreadOpt (fn : Fn) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.condThreadOpt fn.body⟩

/-- Standalone post-`Legal` late-opt wrapper running `condThreadOpt` + `renorm`
(keeping `Opt.lean` untouched until W3 batching). -/
def Func.condThreadLateOpt {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.renorm (Func.condThreadOpt f)

open CondThreadOpt in
/-- `Func.condThreadOpt` parameterized by optional precomputed `CrossPlan` pair. -/
def Func.condThreadOptWith (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.condThreadPass (Func.pathCondOptWith plans? f)

open CondThreadOpt in
/-- `Func.condThreadLateOpt` parameterized by optional precomputed `CrossPlan` pair.
When `plans? = none`, reduces definitionally to `Func.condThreadLateOpt f`. -/
def Func.condThreadLateOptWith (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  match plans? with
  | none => Func.condThreadLateOpt f
  | some _ => Func.renorm (Func.condThreadOptWith plans? f)

attribute [irreducible] Func.condThreadPass

end LeanQbe.T
