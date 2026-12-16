module

public import LeanQbe.T.CondThreadOptCross
public import LeanQbe.T.OptFlatBranchShortcircuit

/-!
# Conditional Branch Threading & Known-Condition Elimination (`LeanQbe.T.CondThreadOpt`)
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T

attribute [local instance] Val.inhabited

/-! ## Part 2: Constant-Arg Branch Threading & Bool-Param Splitting (`condThreadPass`) -/

namespace CondThreadOpt

/-- Typed member lookup (`Member .bool ts`) from a `Nat` parameter position `p`. -/
def splitMember? (p : Nat) (ts : List Ty) : Option (Member .bool ts) :=
  List.casesOn (motive := fun s => Option (Member .bool s)) ts none fun t rest =>
    Nat.casesOn p
      (Ty.casesOn (motive := fun u => Option (Member .bool (u :: rest))) t
        (some .here) (fun _ => none) (fun _ => none) (fun _ _ => none))
      fun n => (splitMember? n rest).map .there
termination_by structural ts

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

mutual
/-- Structural plan guiding constant-arg branch threading and bool-param block splitting. -/
inductive CTPlan : Type
  | leaf
  | node1 (k : CTPlan)
  | node2 (t e : CTPlan)
  | jump (tryInline : Bool)
  | group (acts : List BlockAct) (bs : CTPlanB) (k : CTPlan)

/-- Block-list companion of `CTPlan`. -/
inductive CTPlanB : Type
  | nil
  | cons (b : CTPlan) (bs : CTPlanB)
end

mutual
/-- True iff `p` performs at least one rewrite (split, drop, or jump threading). -/
def CTPlan.hasChanges (p : CTPlan) : Bool :=
  CTPlan.casesOn (motive_1 := fun _ => Bool) p false
    (fun k => k.hasChanges)
    (fun t e => t.hasChanges || e.hasChanges)
    (fun tryInline => tryInline)
    (fun acts bs k =>
      acts.any (fun a => BlockAct.casesOn a (fun kb at_ => !kb || at_) fun _ _ _ _ _ _ => true) ||
      bs.hasChanges || k.hasChanges)
termination_by structural p

/-- Block-list companion of `CTPlan.hasChanges`. -/
def CTPlanB.hasChanges (bs : CTPlanB) : Bool :=
  CTPlanB.casesOn (motive_2 := fun _ => Bool) bs false fun b rest => b.hasChanges || rest.hasChanges
termination_by structural bs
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
def mergeImmLists (xs ys : List (Nat × Nat)) : List (Nat × Nat) :=
  List.casesOn xs ys fun x xs' =>
    List.casesOn ys (x :: xs') fun y ys' => (x.1 + y.1, x.2 + y.2) :: mergeImmLists xs' ys'
termination_by structural xs

/-- Summarize boolean immediate arguments of a `.jump` operand tuple (up to first 64 params). -/
def jumpImmBools (c : Nat) {ts : List Ty} : Tup (Arg K) ts → List (Nat × Nat) :=
  List.casesOn (motive := fun s => Tup (Arg K) s → List (Nat × Nat)) ts (fun _ => [])
    fun t _ xs =>
      Nat.casesOn c [] fun c' =>
        let pair :=
          Ty.casesOn (motive := fun u => Arg K u → Nat × Nat) t
            (fun a => Arg.casesOn a (fun _ => (0, 0)) fun b => if b then (1, 0) else (0, 1))
            (fun _ _ => (0, 0)) (fun _ _ => (0, 0)) (fun _ _ _ => (0, 0)) xs.1
        pair :: jumpImmBools c' xs.2
termination_by structural ts

/-- Merge two `StatTrie`s structurally. -/
def mergeStatTrie (t1 t2 : StatTrie) : StatTrie :=
  Trie.casesOn t1 t2 fun v1 e1 o1 =>
    Trie.casesOn t2 (.node v1 e1 o1) fun v2 e2 o2 =>
      let v := Option.casesOn v1 v2 fun s1 =>
        Option.casesOn v2 (some s1) fun s2 =>
          some ⟨s1.total + s2.total, mergeImmLists s1.immBools s2.immBools⟩
      .node v (mergeStatTrie e1 e2) (mergeStatTrie o1 o2)
termination_by structural t1

/-- Add one jump occurrence `(total := 1, immBools)` at label level `lvl`. -/
def addStat (st : StatTrie) (lvl : Nat) (imms : List (Nat × Nat)) : StatTrie :=
  let s := Option.casesOn (st.find? lvl) ⟨1, imms⟩ fun old =>
    ⟨old.total + 1, mergeImmLists old.immBools imms⟩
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
def readGroupStats (nl len : Nat) (st : StatTrie) : List BlkStat :=
  Nat.casesOn len [] fun len' => st.getD nl {} :: readGroupStats (nl + 1) len' st
termination_by structural len

mutual
/-- Single bottom-up `O(N)` pass collecting per-group incoming jump statistics. -/
def collectStats {rs : List Ty} (nl : Nat) (tf : TFlat rs) : StatTree × StatTrie :=
  TFlat.casesOn (motive_1 := fun _ => StatTree × StatTrie) tf
    (fun _ k => let (sk, st) := collectStats nl k; (.node1 sk, st))
    (fun _ k => let (sk, st) := collectStats nl k; (.node1 sk, st))
    (fun _ k => let (sk, st) := collectStats nl k; (.node1 sk, st))
    (fun _ _ k => let (sk, st) := collectStats nl k; (.node1 sk, st))
    (fun _ _ k => let (sk, st) := collectStats nl k; (.node1 sk, st))
    (fun _ _ _ _ k _ => let (sk, st) := collectStats nl k; (.node1 sk, st))
    (fun _ _ _ _ _ k => let (sk, st) := collectStats nl k; (.node1 sk, st))
    (fun _ _ _ _ k => let (sk, st) := collectStats nl k; (.node1 sk, st))
    (fun _ _ _ body k =>
      let (sb, _) := collectStats 1 body
      let (sk, st) := collectStats nl k
      (.node2 sb sk, st))
    (fun _ t e =>
      let (st1, m1) := collectStats nl t
      let (st2, m2) := collectStats nl e
      (.node2 st1 st2, mergeStatTrie m1 m2))
    (fun j args =>
      if j < nl then (.leaf, addStat .empty (nl - 1 - j) (jumpImmBools 64 args))
      else (.leaf, .empty))
    (fun _ => (.leaf, .empty)) (fun _ _ _ => (.leaf, .empty)) (.leaf, .empty)
    (fun {sig} bs k =>
      let nl' := nl + sig.length
      let (sbs, mb) := collectStatsB nl' bs
      let (sk, mk) := collectStats nl' k
      let m := mergeStatTrie mb mk
      let gStats := readGroupStats nl sig.length m
      (.group gStats sbs sk, m))
termination_by structural tf

/-- Block-list companion of `collectStats`. -/
def collectStatsB {rs : List Ty} (nl : Nat) {sig : List (List Ty)}
    (bs : TBlocks rs sig) : StatTreeB × StatTrie :=
  TBlocks.casesOn (motive_2 := fun _ _ => StatTreeB × StatTrie) bs (.nil, .empty)
    fun b rest =>
      let (sb, mb) := collectStats nl b
      let (sbs, mbs) := collectStatsB nl rest
      (.cons sb sbs, mergeStatTrie mb mbs)
termination_by structural bs
end

/-- Safe total pure opcodes eligible for constant-arg branch evaluation in `tryThread`. -/
def isThreadSafeOp {sig rs : List Ty} (code : OpCode sig rs) : Bool :=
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

/-- Bounded AST node count for `TFlat` (returns `none` if `> budget` or contains `.group`). -/
def tflatSmallNoGroup? {rs : List Ty} (budget : Nat) (tf : TFlat rs) : Option Nat :=
  TFlat.casesOn (motive_1 := fun _ => Option Nat) tf
    (fun _ k => Nat.casesOn budget none fun b => (tflatSmallNoGroup? b k).map (· + 1))
    (fun _ k => Nat.casesOn budget none fun b => (tflatSmallNoGroup? b k).map (· + 1))
    (fun _ k => Nat.casesOn budget none fun b => (tflatSmallNoGroup? b k).map (· + 1))
    (fun _ _ k => Nat.casesOn budget none fun b => (tflatSmallNoGroup? b k).map (· + 1))
    (fun _ _ k => Nat.casesOn budget none fun b => (tflatSmallNoGroup? b k).map (· + 1))
    (fun _ _ _ _ k _ => Nat.casesOn budget none fun b => (tflatSmallNoGroup? b k).map (· + 1))
    (fun _ _ _ _ _ k => Nat.casesOn budget none fun b => (tflatSmallNoGroup? b k).map (· + 1))
    (fun _ _ _ _ k => Nat.casesOn budget none fun b => (tflatSmallNoGroup? b k).map (· + 1))
    (fun _ _ _ _ _ => none)
    (fun _ t e =>
      Nat.casesOn budget none fun b =>
        Option.casesOn (tflatSmallNoGroup? b t) none fun st =>
          Option.casesOn (tflatSmallNoGroup? (b - st) e) none fun se => some (1 + st + se))
    (fun _ _ => if budget > 0 then some 1 else none)
    (fun _ => if budget > 0 then some 1 else none)
    (fun _ _ _ => if budget > 0 then some 1 else none)
    (if budget > 0 then some 1 else none)
    (fun _ _ => none)
termination_by structural tf

mutual
/-- Check whether `tf` contains a jump targeting label index `targetIdx`. -/
def tflatJumpsTo {rs : List Ty} (targetIdx : Nat) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ k => tflatJumpsTo targetIdx k) (fun _ k => tflatJumpsTo targetIdx k)
    (fun _ k => tflatJumpsTo targetIdx k) (fun _ _ k => tflatJumpsTo targetIdx k)
    (fun _ _ k => tflatJumpsTo targetIdx k) (fun _ _ _ _ k _ => tflatJumpsTo targetIdx k)
    (fun _ _ _ _ _ k => tflatJumpsTo targetIdx k) (fun _ _ _ _ k => tflatJumpsTo targetIdx k)
    (fun _ _ _ _ k => tflatJumpsTo targetIdx k)
    (fun _ t e => tflatJumpsTo targetIdx t || tflatJumpsTo targetIdx e)
    (fun j _ => j == targetIdx) (fun _ => false) (fun _ _ _ => false) false
    (fun {sig} bs k =>
      tblocksJumpsTo (targetIdx + sig.length) bs || tflatJumpsTo (targetIdx + sig.length) k)
termination_by structural tf

/-- Block-list companion of `tflatJumpsTo`. -/
def tblocksJumpsTo {rs : List Ty} (targetIdx : Nat) {sig : List (List Ty)}
    (bs : TBlocks rs sig) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) bs false fun b rest =>
    tflatJumpsTo targetIdx b || tblocksJumpsTo targetIdx rest
termination_by structural bs
end

/-- Evaluator environment for `TFlat` head simulation during Phase 1 oracle planning. -/
abbrev SimEnv := Nat → Option ((t : Ty) × Val t)

/-- Look up an `Arg K t` at de Bruijn index `idx` under `nv` and `SimEnv`. -/
def simArg (env : SimEnv) (nv : Nat) {t : Ty} (a : Arg K t) : Option (Val t) :=
  Arg.casesOn a
    (fun idx =>
      if idx < nv then Option.casesOn (env (nv - 1 - idx)) none fun p => castTy p.1 t p.2
      else none)
    some

/-- Look up all operands in `Tup (Arg K) ts`. -/
def simArgs (env : SimEnv) (nv : Nat) {ts : List Ty} : Tup (Arg K) ts → Option (Tup Val ts) :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Option (Tup Val s)) ts (fun _ => some ())
    fun _ _ xs =>
      Option.casesOn (simArg env nv xs.1) none fun v =>
        Option.casesOn (simArgs env nv xs.2) none fun vs => some (v, vs)
termination_by structural ts

/-- Extend `SimEnv` with constant `c` at `nv`, or `none` if unknown. -/
def simPush (env : SimEnv) (nv : Nat) (t : Ty) (v? : Option (Val t)) : SimEnv :=
  fun k => if k == nv then v?.map fun v => ⟨t, v⟩ else env k

/-- Extend `SimEnv` with `Tup Val ts` starting at `nv`. -/
def simPushConsts (env : SimEnv) (nv : Nat) {ts : List Ty} : Option (Tup Val ts) → SimEnv :=
  List.casesOn (motive := fun s => Option (Tup Val s) → SimEnv) ts (fun _ => env) fun t rest o =>
    Option.casesOn o
      (simPushConsts (simPush env nv t none) (nv + 1) (ts := rest) none)
      fun vs => simPushConsts (simPush env nv t (some vs.1)) (nv + 1) (some vs.2)
termination_by structural ts

/-- Simulate one `isThreadSafeOp` step in `simCanThread`. -/
def simLetStep (env : SimEnv) (nv : Nat) {sig dts : List Ty}
    (code : OpCode sig dts) (args : Tup (Arg K) sig) : Option (Tup Val dts) :=
  let fb {s r : List Ty} (c : OpCode s r) (a : Tup (Arg K) s) : Option (Tup Val r) :=
    if isThreadSafeOp c then (simArgs env nv a).bind c.eval? else none
  OpCode.casesOn (motive := fun s r _ => OpCode s r → Tup (Arg K) s → Option (Tup Val r)) code
    (fun _ _ a => (simArg env nv a.1).map fun v => (v, ()))
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ _ _ _ => fb) (fun _ => fb)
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

/-- Initialize `SimEnv` from jump operand constants. -/
def simInitEnv (env : SimEnv) (nv : Nat) {us : List Ty} : Tup (Arg K) us → SimEnv :=
  List.casesOn (motive := fun s => Tup (Arg K) s → SimEnv) us (fun _ => env) fun u _ xs =>
    let v? := Arg.casesOn xs.1 (fun _ => none) some
    simInitEnv (simPush env nv u v?) (nv + 1) xs.2
termination_by structural us

/-- Simulate the head of a `TFlat` block `b` (bound with `ts` params) on incoming jump operands
`jumpArgs`, returning `true` iff `tryThread` can inline it cleanly. -/
def simCanThread {rs : List Ty} (blockSelfIdx : Nat) (ts : List Ty) (b : TFlat rs)
    (jumpArgs : Tup (Arg K) ts) : Bool :=
  let env0 := simInitEnv (fun _ => none) 0 jumpArgs
  let rec go (fuel : Nat) (resolved : Bool) (nv : Nat) (env : SimEnv) (tf : TFlat rs) : Bool :=
    let checkTail (e : TFlat rs) : Bool :=
      let budget := if resolved then 8 else 3
      (tflatSmallNoGroup? budget e).isSome && !tflatJumpsTo blockSelfIdx e
    TFlat.casesOn (motive_1 := fun _ => Bool) tf
      (fun {dts} op k =>
        Nat.casesOn fuel false fun fuel' =>
          Option.casesOn (simLetStep env nv op.code op.args) (checkTail (.let_ op k)) fun res =>
            go fuel' resolved (nv + dts.length) (simPushConsts env nv (some res)) k)
      (fun s k => checkTail (.roAddr s k)) (fun s k => checkTail (.fnAddr s k))
      (fun t a k => checkTail (.load t a k)) (fun v a k => checkTail (.store v a k))
      (fun f _ bs args k h => checkTail (.call f bs (hint := h) args k))
      (fun tbl _ bs idx args k => checkTail (.callTable tbl bs idx args k))
      (fun fn _ bs args k => checkTail (.callInd fn bs args k))
      (fun sz al ts' body k => checkTail (.stackalloc sz al ts' body k))
      (fun c t e =>
        Nat.casesOn fuel false fun fuel' =>
          Option.casesOn (simArg env nv c) (checkTail (.jnz c t e)) fun bv =>
            Bool.casesOn bv (go fuel' true nv env e) (go fuel' true nv env t))
      (fun j args => checkTail (.jump j args)) (fun vs => checkTail (.ret vs))
      (fun f _ args => checkTail (.exit f args)) (checkTail .hlt)
      (fun bs k => checkTail (.group bs k))
  go 4 false ts.length env0 b

/-- Block descriptor in the top-down `buildCTPlan` environment. -/
structure BlockOracleInfo (rs : List Ty) where
  ts : List Ty
  body : TFlat rs
  act : BlockAct
  selfIdx : Nat

mutual
/-- Exact AST node count of a `TFlat` expression (including nested `.group` blocks). -/
def ctFlatSize {rs : List Ty} (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun _ k => 1 + ctFlatSize k) (fun _ k => 1 + ctFlatSize k) (fun _ k => 1 + ctFlatSize k)
    (fun _ _ k => 1 + ctFlatSize k) (fun _ _ k => 1 + ctFlatSize k)
    (fun _ _ _ _ k _ => 1 + ctFlatSize k) (fun _ _ _ _ _ k => 1 + ctFlatSize k)
    (fun _ _ _ _ k => 1 + ctFlatSize k) (fun _ _ _ body k => 1 + ctFlatSize body + ctFlatSize k)
    (fun _ t e => 1 + ctFlatSize t + ctFlatSize e)
    (fun _ _ => 1) (fun _ => 1) (fun _ _ _ => 1) 1
    (fun bs k => 1 + ctBlocksSize bs + ctFlatSize k)
termination_by structural tf

/-- Total AST node count across all blocks in a `TBlocks` tuple. -/
def ctBlocksSize {rs : List Ty} {s : List (List Ty)} (bs : TBlocks rs s) : Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat) bs 0 fun b rest => ctFlatSize b + ctBlocksSize rest
termination_by structural bs
end

mutual
/-- True iff `tf` contains any `.call` instruction (used to avoid duplicating call sites). -/
def ctHasCall {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ k => ctHasCall k) (fun _ k => ctHasCall k) (fun _ k => ctHasCall k)
    (fun _ _ k => ctHasCall k) (fun _ _ k => ctHasCall k)
    (fun _ _ _ _ _ _ => true) (fun _ _ _ _ _ _ => true) (fun _ _ _ _ _ => true)
    (fun _ _ _ _ _ => true) (fun _ t e => ctHasCall t || ctHasCall e)
    (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
    (fun bs k => ctBlocksHasCall bs || ctHasCall k)
termination_by structural tf

/-- Block-list companion of `ctHasCall`. -/
def ctBlocksHasCall {rs : List Ty} {s : List (List Ty)} (bs : TBlocks rs s) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) bs false fun b rest =>
    ctHasCall b || ctBlocksHasCall rest
termination_by structural bs
end

/-- All-`false` reachability mask of length `n` (kernel-friendly `List Bool`). -/
def ctMaskFalse (n : Nat) : List Bool :=
  Nat.casesOn n [] fun n' => false :: ctMaskFalse n'
termination_by structural n

/-- Set entry `idx` in a `List Bool` reachability mask to `true`. -/
def ctMaskSet (i : Nat) (xs : List Bool) : List Bool :=
  List.casesOn xs [] fun x rest => Nat.casesOn i (true :: rest) fun i' => x :: ctMaskSet i' rest
termination_by structural xs

/-- Elementwise OR of two `List Bool` reachability masks. -/
def ctMaskOr (xs ys : List Bool) : List Bool :=
  List.casesOn xs ys fun x xs' =>
    List.casesOn ys (x :: xs') fun y ys' => (x || y) :: ctMaskOr xs' ys'
termination_by structural xs

mutual
/-- Accumulate into `acc` (length `n`) the blocks `[0..n)` of a `.group` at de Bruijn label
offset `shift` directly jumped to by `tf`. -/
def ctDirectRefs {rs : List Ty} (shift n : Nat) (tf : TFlat rs) (acc : List Bool) : List Bool :=
  TFlat.casesOn (motive_1 := fun _ => List Bool) tf
    (fun _ k => ctDirectRefs shift n k acc) (fun _ k => ctDirectRefs shift n k acc)
    (fun _ k => ctDirectRefs shift n k acc) (fun _ _ k => ctDirectRefs shift n k acc)
    (fun _ _ k => ctDirectRefs shift n k acc) (fun _ _ _ _ k _ => ctDirectRefs shift n k acc)
    (fun _ _ _ _ _ k => ctDirectRefs shift n k acc) (fun _ _ _ _ k => ctDirectRefs shift n k acc)
    (fun _ _ _ _ k => ctDirectRefs shift n k acc)
    (fun _ t e => ctDirectRefs shift n e (ctDirectRefs shift n t acc))
    (fun j _ => if j ≥ shift && j - shift < n then ctMaskSet (n - 1 - (j - shift)) acc else acc)
    (fun _ => acc) (fun _ _ _ => acc) acc
    (fun {sig} bs k =>
      ctDirectRefs (shift + sig.length) n k (ctDirectRefsB (shift + sig.length) n bs acc))
termination_by structural tf

/-- Block-list companion of `ctDirectRefs`. -/
def ctDirectRefsB {rs : List Ty} (shift n : Nat) {s : List (List Ty)}
    (bs : TBlocks rs s) (acc : List Bool) : List Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => List Bool) bs acc fun b rest =>
    ctDirectRefsB shift n rest (ctDirectRefs shift n b acc)
termination_by structural bs
end

/-- Per-block adjacency masks within an `n`-block `.group`. -/
def ctBlocksAdj {rs : List Ty} (n : Nat) {s : List (List Ty)} (bs : TBlocks rs s) :
    List (List Bool) :=
  TBlocks.casesOn (motive_2 := fun _ _ => List (List Bool)) bs [] fun b rest =>
    ctDirectRefs 0 n b (ctMaskFalse n) :: ctBlocksAdj n rest
termination_by structural bs

/-- One closure step OR-ing adjacency masks for every currently reachable block. -/
def ctCloseStep (ms : List Bool) (adjs : List (List Bool)) (acc : List Bool) : List Bool :=
  List.casesOn ms acc fun m ms' =>
    List.casesOn adjs acc fun a adjs' =>
      ctCloseStep ms' adjs' (if m then ctMaskOr a acc else acc)
termination_by structural ms

/-- Transitive reachability closure of `cur` under `adjs` (bounded by `fuel`). -/
def ctCloseMask (adjs : List (List Bool)) (fuel : Nat) (cur : List Bool) : List Bool :=
  Nat.casesOn fuel cur fun fuel' =>
    let next := ctCloseStep cur adjs cur
    if next == cur then cur else ctCloseMask adjs fuel' next
termination_by structural fuel

/-- Total `(size, hasCall)` over blocks of `bs` reachable from BOTH arms (`mT` and `mE`). -/
def ctBlocksSharedCost {rs : List Ty} (mT mE : List Bool) {s : List (List Ty)}
    (bs : TBlocks rs s) : Nat × Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat × Bool) bs (0, false) fun b rest =>
    List.casesOn mT (0, false) fun bT mT' =>
      List.casesOn mE (0, false) fun bE mE' =>
        let (restSz, restCall) := ctBlocksSharedCost mT' mE' rest
        if bT && bE then (ctFlatSize b + restSz, ctHasCall b || restCall)
        else (restSz, restCall)
termination_by structural bs

/-- Peel inner-group and pure `.let_` wrappers to find a head `.jnz (.var idx)` testing a boolean
parameter of the enclosing block with constant callers, budgeting only blocks actually duplicated
across both live split arms (up to `48` call-free nodes when `dynJ == 0`, `16` otherwise, and `0`
duplication cost when only a single constant arm survives).
Returns `(paramIdx, trueArm, falseArm, hadWrapper)`. -/
def findSplitCandidate? {rs : List Ty} (grpBudget : Nat) (ts : List Ty) (st : BlkStat)
    (b : TFlat rs) (depth0 : Nat) (wrapped0 : Bool) :
    Option (Nat × TFlat rs × TFlat rs × Bool) :=
  let rec peel (grpCap depth lblShift : Nat) (wrapped : Bool) (tf : TFlat rs) :
      Option (Nat × TFlat rs × TFlat rs × Bool × Nat) :=
    TFlat.casesOn (motive_1 := fun _ => Option (Nat × TFlat rs × TFlat rs × Bool × Nat)) tf
      (fun {dts} _ k => peel grpCap (depth + dts.length) lblShift true k)
      (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
      (fun _ _ _ _ _ => none)
      (fun c t e =>
        Arg.casesOn c
          (fun idx =>
            if idx ≥ depth && idx - depth < ts.length then
              let p := ts.length - 1 - (idx - depth)
              Option.casesOn (splitMember? p ts) none fun _ =>
                let (tJ, fJ) := (st.immBools.drop p).headD (0, 0)
                if tJ + fJ > 0 then some (p, t, e, wrapped, lblShift) else none
            else none)
          fun _ => none)
      (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none
      (fun {sig} bs k =>
        let bsz := ctBlocksSize bs
        if bsz ≤ grpCap then peel (grpCap - bsz) depth (lblShift + sig.length) true k
        else none)
  Option.casesOn (peel 512 depth0 0 wrapped0 b) none fun r =>
    let (p, t, e, wrapped, totalShift) := r
    if !wrapped then some (p, t, e, false)
    else
      let (tJ, fJ) := (st.immBools.drop p).headD (0, 0)
      let dynJ := st.total - tJ - fJ
      if (tJ == 0 || fJ == 0) && dynJ == 0 then some (p, t, e, true)
      else
        let rec dupCost (remShift : Nat) (tf : TFlat rs) : Nat × Bool :=
          TFlat.casesOn (motive_1 := fun _ => Nat × Bool) tf
            (fun _ k => dupCost remShift k)
            (fun _ _ => (0, false)) (fun _ _ => (0, false)) (fun _ _ _ => (0, false))
            (fun _ _ _ => (0, false)) (fun _ _ _ _ _ _ => (0, false))
            (fun _ _ _ _ _ _ => (0, false)) (fun _ _ _ _ _ => (0, false))
            (fun _ _ _ _ _ => (0, false)) (fun _ _ _ => (0, false))
            (fun _ _ => (0, false)) (fun _ => (0, false)) (fun _ _ _ => (0, false)) (0, false)
            (fun {sig} bs k =>
              let n := sig.length
              let innerShift := remShift - n
              let (subSz, subCall) := dupCost innerShift k
              if n > 16 then (ctBlocksSize bs + subSz, ctBlocksHasCall bs || subCall)
              else
                let adj := ctBlocksAdj n bs
                let mT := ctCloseMask adj n (ctDirectRefs innerShift n t (ctMaskFalse n))
                let mE := ctCloseMask adj n (ctDirectRefs innerShift n e (ctMaskFalse n))
                let (shSz, shCall) := ctBlocksSharedCost mT mE bs
                (shSz + subSz, shCall || subCall))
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
    let isPureRet := TFlat.casesOn (motive_1 := fun _ => Bool) b
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
      (fun _ _ => false) (fun _ => true) (fun _ _ _ => false) false (fun _ _ => false)
    if !selfRec && (((!isPureRet || st.total ≤ 1) && (tflatSmallNoGroup? 1 b).isSome) ||
        (!splitOnly && st.total ≤ 1 && (tflatSmallNoGroup? 3 b).isSome)) then
      .keep false true
    else
      Option.casesOn (findSplitCandidate? 16 ts st b 0 false)
        (let hasGroupHead := TFlat.casesOn (motive_1 := fun _ => Bool) b
          (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
          (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
          (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
          (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false (fun _ _ => true)
         .keep true (st.total > 0 && !hasGroupHead && !splitOnly && !(isPureRet && st.total ≥ 2)))
        fun r =>
          let (p, t, e, wrapped) := r
          let (tJ, fJ) := (st.immBools.drop p).headD (0, 0)
          let dynJ := st.total - tJ - fJ
          let inlT := !wrapped && (tflatSmallNoGroup? 8 t).isSome && !tflatJumpsTo selfIdx t
          let inlF := !wrapped && (tflatSmallNoGroup? 8 e).isSome && !tflatJumpsTo selfIdx e
          let keepT := (!inlT && tJ > 0) || dynJ > 0
          let keepF := (!inlF && fJ > 0) || dynJ > 0
          let keepDisp := dynJ ≥ 2
          .splitBool p keepT keepF keepDisp inlT inlF

/-- Build `List BlockAct × List (Option (BlockOracleInfo rs))` for all blocks in a `.group`. -/
def decideGroupActs {rs : List Ty} (len idx : Nat) {sig : List (List Ty)}
    (bs : TBlocks rs sig) (stats : List BlkStat) (splitOnly : Bool) :
    List BlockAct × List (Option (BlockOracleInfo rs)) :=
  TBlocks.casesOn (motive_2 := fun _ _ => List BlockAct × List (Option (BlockOracleInfo rs))) bs
    ([], []) fun {ts} {_} b rest =>
      let st := stats.headD {}
      let selfIdx := len - 1 - idx
      let act := decideBlockAct selfIdx ts b st splitOnly
      let info : Option (BlockOracleInfo rs) :=
        BlockAct.casesOn act
          (fun _ allowThread => if allowThread then some ⟨ts, b, act, selfIdx⟩ else none)
          (fun _ _ _ _ _ _ => some ⟨ts, b, act, selfIdx⟩)
      let (acts, infos) := decideGroupActs len (idx + 1) rest stats.tail splitOnly
      (act :: acts, info :: infos)
termination_by structural bs

mutual
/-- Top-down `O(N)` planner over `TFlat` + `StatTree`, tracking enclosing `BlockOracleInfo`s
(newest label first, matching de Bruijn label index `0`). -/
def buildCTPlan {rs : List Ty} (env : List (Option (BlockOracleInfo rs)))
    (tf : TFlat rs) (st : StatTree) (splitOnly : Bool := false) : CTPlan :=
  TFlat.casesOn (motive_1 := fun _ => CTPlan) tf
    (fun _ k => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf
      (fun sk => .node1 (buildCTPlan env k sk splitOnly)) (fun _ _ => .leaf) (fun _ _ _ => .leaf))
    (fun _ k => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf
      (fun sk => .node1 (buildCTPlan env k sk splitOnly)) (fun _ _ => .leaf) (fun _ _ _ => .leaf))
    (fun _ k => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf
      (fun sk => .node1 (buildCTPlan env k sk splitOnly)) (fun _ _ => .leaf) (fun _ _ _ => .leaf))
    (fun _ _ k => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf
      (fun sk => .node1 (buildCTPlan env k sk splitOnly)) (fun _ _ => .leaf) (fun _ _ _ => .leaf))
    (fun _ _ k => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf
      (fun sk => .node1 (buildCTPlan env k sk splitOnly)) (fun _ _ => .leaf) (fun _ _ _ => .leaf))
    (fun _ _ _ _ k _ => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf
      (fun sk => .node1 (buildCTPlan env k sk splitOnly)) (fun _ _ => .leaf) (fun _ _ _ => .leaf))
    (fun _ _ _ _ _ k => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf
      (fun sk => .node1 (buildCTPlan env k sk splitOnly)) (fun _ _ => .leaf) (fun _ _ _ => .leaf))
    (fun _ _ _ _ k => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf
      (fun sk => .node1 (buildCTPlan env k sk splitOnly)) (fun _ _ => .leaf) (fun _ _ _ => .leaf))
    (fun _ _ _ body k => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf (fun _ => .leaf)
      (fun sb sk => .node2 (buildCTPlan [none] body sb splitOnly) (buildCTPlan env k sk splitOnly))
      (fun _ _ _ => .leaf))
    (fun _ t e => StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf (fun _ => .leaf)
      (fun st1 se1 => .node2 (buildCTPlan env t st1 splitOnly) (buildCTPlan env e se1 splitOnly))
      (fun _ _ _ => .leaf))
    (fun {ts} j args =>
      StatTree.casesOn (motive_1 := fun _ => CTPlan) st
        (Option.casesOn ((env.drop j).headD none) (.jump false) fun info =>
          if h : info.ts = ts then
            let args' : Tup (Arg K) info.ts := h ▸ args
            BlockAct.casesOn info.act
              (fun _ allowThread =>
                if allowThread then .jump (simCanThread info.selfIdx info.ts info.body args')
                else .jump false)
              (fun p _ _ _ inlT inlF =>
                Option.casesOn (splitMember? p info.ts) (.jump false) fun m =>
                  Arg.casesOn (getTupMem m args') (fun _ => .jump false) fun bv =>
                    .jump (if bv then inlT else inlF))
          else .jump false)
        (fun _ => .leaf) (fun _ _ => .leaf) (fun _ _ _ => .leaf))
    (fun _ => .leaf) (fun _ _ _ => .leaf) .leaf
    (fun {sig} bs k =>
      StatTree.casesOn (motive_1 := fun _ => CTPlan) st .leaf (fun _ => .leaf) (fun _ _ => .leaf)
        fun blkStats sbs sk =>
          let (acts, newInfos) := decideGroupActs sig.length 0 bs blkStats splitOnly
          let env' := newInfos.reverse ++ env
          .group acts (buildCTPlanB env' bs sbs splitOnly) (buildCTPlan env' k sk splitOnly))
termination_by structural tf

/-- Block-list companion of `buildCTPlan`. -/
def buildCTPlanB {rs : List Ty} (env : List (Option (BlockOracleInfo rs)))
    {sig : List (List Ty)} (bs : TBlocks rs sig) (stb : StatTreeB)
    (splitOnly : Bool := false) : CTPlanB :=
  TBlocks.casesOn (motive_2 := fun _ _ => CTPlanB) bs .nil fun b rest =>
    StatTreeB.casesOn (motive_2 := fun _ => CTPlanB) stb .nil fun sb sbs =>
      .cons (buildCTPlan env b sb splitOnly) (buildCTPlanB env rest sbs splitOnly)
termination_by structural bs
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
    (args : Tup (Arg W) ts) (tgt : CTTarget V L ts) : Bool :=
  CTTarget.casesOn (motive := fun _ => Bool) tgt (fun _ => true) false
    fun m lT? lF? lD? =>
      Arg.casesOn (getTupMem m args)
        (fun _ => lD?.isSome || (lT?.isSome && lF?.isSome))
        fun b => if b then lT?.isSome else lF?.isSome

/-- Emit a jump/branch for a validated `CTTarget` (falling back to `.hlt` only if `canEmit` is false
or an abstract `.var none` leaks). -/
def CTTarget.emit {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (args : Tup (Arg (CTOptV V)) ts) (tgt : CTTarget V L ts) : Expr V L rs :=
  CTTarget.casesOn (motive := fun _ => Expr V L rs) tgt
    (fun l => Option.casesOn (toRealArgs? args) .hlt (.jump l))
    .hlt
    fun m lT? lF? lD? =>
      Arg.casesOn (getTupMem m args)
        (fun v? =>
          Option.casesOn v? .hlt fun v =>
            Option.casesOn lD?
              (Option.casesOn lT? .hlt fun lT =>
                Option.casesOn lF? .hlt fun lF =>
                  Option.casesOn (toRealArgs? (dropTupMem m args)) .hlt fun ra =>
                    .jnz (.var v) (.jump lT ra) (.jump lF ra))
              fun lD => Option.casesOn (toRealArgs? args) .hlt (.jump lD))
        fun b =>
          Bool.casesOn b
            (Option.casesOn lF? .hlt fun lF =>
              Option.casesOn (toRealArgs? (dropTupMem m args)) .hlt (.jump lF))
            (Option.casesOn lT? .hlt fun lT =>
              Option.casesOn (toRealArgs? (dropTupMem m args)) .hlt (.jump lT))

/-- Emit a `.jump` through a `CTLabel` (trying `inline?` when `tryInline = true`). -/
def CTLabel.emitJump {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (tryInline : Bool) (j : CTLabel V L rs ts) (args : Tup (Arg (CTOptV V)) ts) : Expr V L rs :=
  if tryInline then Option.casesOn (j.inline? args) (j.target.emit args) id
  else j.target.emit args

/-- Tuple of immediate constants from `Tup Val ts`. -/
def immsTup {V : Ty → Type} {ts : List Ty} : Tup Val ts → Tup (Arg V) ts :=
  List.casesOn (motive := fun s => Tup Val s → Tup (Arg V) s) ts (fun _ => ()) fun _ _ xs =>
    (.imm xs.1, immsTup xs.2)
termination_by structural ts

/-- Single shared helper evaluating `.copy` and constant `isThreadSafeOp` operations over
flattened operands `Tup (Arg V) sig`. -/
def evalThreadLet? {V : Ty → Type} {sig dts : List Ty} (code : OpCode sig dts)
    (args : Tup (Arg V) sig) : Option (Tup (Arg V) dts) :=
  let fb {s r : List Ty} (c : OpCode s r) (a : Tup (Arg V) s) : Option (Tup (Arg V) r) :=
    if isThreadSafeOp c then ((tupImms? a).bind c.eval?).map immsTup else none
  OpCode.casesOn (motive := fun s r _ => OpCode s r → Tup (Arg V) s → Option (Tup (Arg V) r)) code
    (fun _ _ a => some (a.1, ()))
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ _ _ _ => fb) (fun _ => fb)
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

/-- Step-by-step constant/copy reduction of the head of an expression along `p : CTPlan`,
returning `(resolvedBranch?, p', e')` when at most `fuel` head steps finish. -/
def peelThreadHead {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fuel : Nat) (res : Bool) (p : CTPlan)
    (e : Expr (Arg (CTOptV V)) (CTLabel V L rs) rs) :
    Bool × CTPlan × Expr (Arg (CTOptV V)) (CTLabel V L rs) rs :=
  Nat.casesOn fuel (res, p, e) fun fuel' =>
    CTPlan.casesOn (motive_1 := fun _ => Bool × CTPlan × Expr (Arg (CTOptV V)) (CTLabel V L rs) rs)
      p (res, .leaf, e)
      (fun pk =>
        Expr.casesOn
          (motive_1 := fun _ => Bool × CTPlan × Expr (Arg (CTOptV V)) (CTLabel V L rs) rs) e
          (fun op k =>
            Option.casesOn (evalThreadLet? op.code (flattenArgs op.args))
              (res, .node1 pk, .let_ op k)
              fun out => peelThreadHead fuel' res pk (k out))
          (fun _ _ => (res, .node1 pk, e)) (fun _ _ => (res, .node1 pk, e))
          (fun _ _ _ => (res, .node1 pk, e)) (fun _ _ _ => (res, .node1 pk, e))
          (fun _ _ _ _ _ _ => (res, .node1 pk, e)) (fun _ _ _ _ _ _ => (res, .node1 pk, e))
          (fun _ _ _ _ _ => (res, .node1 pk, e)) (fun _ _ _ _ _ => (res, .node1 pk, e))
          (fun _ _ _ => (res, .node1 pk, e)) (fun _ _ => (res, .node1 pk, e))
          (fun _ => (res, .node1 pk, e)) (fun _ _ _ => (res, .node1 pk, e))
          (res, .node1 pk, e) (fun _ _ => (res, .node1 pk, e)))
      (fun pt pe =>
        Expr.casesOn
          (motive_1 := fun _ => Bool × CTPlan × Expr (Arg (CTOptV V)) (CTLabel V L rs) rs) e
          (fun _ _ => (res, .node2 pt pe, e)) (fun _ _ => (res, .node2 pt pe, e))
          (fun _ _ => (res, .node2 pt pe, e)) (fun _ _ _ => (res, .node2 pt pe, e))
          (fun _ _ _ => (res, .node2 pt pe, e)) (fun _ _ _ _ _ _ => (res, .node2 pt pe, e))
          (fun _ _ _ _ _ _ => (res, .node2 pt pe, e)) (fun _ _ _ _ _ => (res, .node2 pt pe, e))
          (fun _ _ _ _ _ => (res, .node2 pt pe, e))
          (fun c t e' =>
            Arg.casesOn (flattenArg c) (fun _ => (res, .node2 pt pe, .jnz c t e')) fun bv =>
              Bool.casesOn bv (peelThreadHead fuel' true pe e') (peelThreadHead fuel' true pt t))
          (fun _ _ => (res, .node2 pt pe, e)) (fun _ => (res, .node2 pt pe, e))
          (fun _ _ _ => (res, .node2 pt pe, e)) (res, .node2 pt pe, e)
          (fun _ _ => (res, .node2 pt pe, e)))
      (fun ti => (res, .jump ti, e))
      (fun acts bs k => (res, .group acts bs k, e))
termination_by structural fuel

/-- Validate a `.group`-free inline snippet against `plan` within AST budget `budget`, ensuring
every reachable `.jump` has `j.target.canEmit args' = true` or `(j.inline? args').isSome = true`,
binding runtime results to abstract `.var none` so branch validation never speculates defaults. -/
def validateInline {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (budget : Nat) (plan : CTPlan)
    (e : Expr (Arg (CTOptV V)) (CTLabel V L rs) rs) : Option Nat :=
  Nat.casesOn budget none fun b =>
    CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan
      (Expr.casesOn (motive_1 := fun _ => Option Nat) e
        (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
        (fun _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
        (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
        (fun _ _ => none) (fun _ => some 1) (fun _ _ _ => some 1) (some 1) (fun _ _ => none))
      (fun pk =>
        Expr.casesOn (motive_1 := fun _ => Option Nat) e
          (fun {dts} op k =>
            Option.casesOn (evalThreadLet? op.code (flattenArgs op.args))
              ((validateInline b pk (k (noneArgTup dts))).map (· + 1))
              fun out => validateInline (b + 1) pk (k out))
          (fun _ k => (validateInline b pk (k (.var none))).map (· + 1))
          (fun _ k => (validateInline b pk (k (.var none))).map (· + 1))
          (fun _ _ k => (validateInline b pk (k (.var none))).map (· + 1))
          (fun _ _ k => (validateInline b pk k).map (· + 1))
          (fun _ _ bs _ k _ => (validateInline b pk (k (noneArgTup bs))).map (· + 1))
          (fun _ _ bs _ _ k => (validateInline b pk (k (noneArgTup bs))).map (· + 1))
          (fun _ _ bs _ k => (validateInline b pk (k (noneArgTup bs))).map (· + 1))
          (fun _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none)
          (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none))
      (fun pt pe =>
        Expr.casesOn (motive_1 := fun _ => Option Nat) e
          (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
          (fun _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
          (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
          (fun c t e' =>
            Arg.casesOn (flattenArg c)
              (fun _ => do
                let st ← validateInline b pt t
                let se ← validateInline (b - st) pe e'
                pure (1 + st + se))
              fun bv => Bool.casesOn bv
                (validateInline (b + 1) pe e') (validateInline (b + 1) pt t))
          (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none))
      (fun _ =>
        Expr.casesOn (motive_1 := fun _ => Option Nat) e
          (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
          (fun _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
          (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
          (fun j args =>
            let args' := flattenArgs args
            if j.target.canEmit args' || (j.inline? args').isSome then some 1 else none)
          (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none))
      (fun _ _ _ => none)
termination_by structural plan

/-- Non-`.group` single-pass rewriter used exclusively inside validated inline snippets. -/
def rewriteCTInline {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (plan : CTPlan)
    (e : Expr (Arg (CTOptV V)) (CTLabel V L rs) rs) : Expr V L rs :=
  CTPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan
    (Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
      (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt) (fun _ _ => .hlt)
      (fun vs => Option.casesOn (toRealArgs? (flattenArgs vs)) .hlt .ret)
      (fun f _ args => Option.casesOn (toRealArgs? (flattenArgs args)) .hlt (.exit f))
      .hlt (fun _ _ => .hlt))
    (fun pk =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun ⟨code, args⟩ k =>
          let args' := flattenArgs args
          match evalThreadLet? code args' with
          | some out => rewriteCTInline pk (k out)
          | none =>
            match toRealArgs? args' with
            | some rargs => .let_ ⟨code, rargs⟩ fun xs => rewriteCTInline pk (k (toOptArgTup xs))
            | none => .hlt)
        (fun sym k => .roAddr sym fun p => rewriteCTInline pk (k (.var (some p))))
        (fun sym k => .fnAddr sym fun p => rewriteCTInline pk (k (.var (some p))))
        (fun t a k =>
          Option.casesOn (toRealArg? (flattenArg a)) .hlt fun ra =>
            .load t ra fun v => rewriteCTInline pk (k (.var (some v))))
        (fun v a k =>
          Option.casesOn (toRealArg? (flattenArg v)) .hlt fun rv =>
            Option.casesOn (toRealArg? (flattenArg a)) .hlt fun ra =>
              .store rv ra (rewriteCTInline pk k))
        (fun f _ _ args k h =>
          Option.casesOn (toRealArgs? (flattenArgs args)) .hlt fun rargs =>
            .call f (hint := h) rargs fun xs => rewriteCTInline pk (k (toOptArgTup xs)))
        (fun tbl _ _ idx args k =>
          Option.casesOn (toRealArg? (flattenArg idx)) .hlt fun ridx =>
            Option.casesOn (toRealArgs? (flattenArgs args)) .hlt fun rargs =>
              .callTable tbl ridx rargs fun xs => rewriteCTInline pk (k (toOptArgTup xs)))
        (fun fn _ _ args k =>
          Option.casesOn (toRealArg? (flattenArg fn)) .hlt fun rfn =>
            Option.casesOn (toRealArgs? (flattenArgs args)) .hlt fun rargs =>
              .callInd rfn rargs fun xs => rewriteCTInline pk (k (toOptArgTup xs)))
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt) (fun _ _ => .hlt)
        (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun pt pe =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt)
        (fun c t e' =>
          match flattenArg c with
          | .imm true => rewriteCTInline pt t
          | .imm false => rewriteCTInline pe e'
          | .var (some v) => .jnz (.var v) (rewriteCTInline pt t) (rewriteCTInline pe e')
          | .var none => .hlt)
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun _ =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun j args =>
          let args' := flattenArgs args
          if j.target.canEmit args' then j.target.emit args'
          else Option.casesOn (j.inline? args') .hlt id)
        (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun _ _ _ => .hlt)
termination_by structural plan

/-- Try attaching a depth-1 inline closure onto `l` using `pb` and block function `b`. -/
def tryMakeInlineLabel {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (act : BlockAct) (pb : CTPlan)
    (b : Tup (Arg (CTOptV V)) ts → Expr (Arg (CTOptV V)) (CTLabel V L rs) rs)
    (l : CTLabel V L rs ts) : CTLabel V L rs ts :=
  BlockAct.casesOn act
    (fun _ allowThread =>
      Bool.casesOn allowThread l
        ⟨l.target, fun args =>
          let (res, p', e') := peelThreadHead 4 false pb (b args)
          let budget := if res then 8 else 3
          if (validateInline budget p' e').isSome then
            some (rewriteCTInline p' e')
          else none⟩)
    (fun _ _ _ _ inlT inlF =>
      if inlT || inlF then
        ⟨l.target, fun args =>
          let (res, p', e') := peelThreadHead 4 false pb (b args)
          if res && (validateInline 8 p' e').isSome then
            some (rewriteCTInline p' e')
          else none⟩
      else l)

/-- Attach bounded head-inlining closures `inline?` onto `lsNoInl`. -/
def attachInlines {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs : Blocks (Arg (CTOptV V)) (CTLabel V L rs) rs sig) :
    Tup (CTLabel V L rs) sig → Tup (CTLabel V L rs) sig :=
  Blocks.casesOn
    (motive_2 := fun s _ => Tup (CTLabel V L rs) s → Tup (CTLabel V L rs) s) bs
    (fun _ => ())
    fun b rest xs =>
      List.casesOn acts (xs.1, attachInlines [] .nil rest xs.2) fun a acts' =>
        CTPlanB.casesOn (motive_2 := fun _ => Tup (CTLabel V L rs) (_ :: _)) pbs
          (xs.1, attachInlines [] .nil rest xs.2)
          fun pb pbs' =>
            (tryMakeInlineLabel a pb b xs.1, attachInlines acts' pbs' rest xs.2)
termination_by structural bs

/-- Slice `Tup L (as ++ bs)` into `(headTargets, tailLabels)`. -/
def splitLabelTup {L : List Ty → Type} (as bs : List (List Ty)) :
    Tup L (as ++ bs) → Tup L as × Tup L bs :=
  List.casesOn (motive := fun s => Tup L (s ++ bs) → Tup L s × Tup L bs) as (fun js => ((), js))
    fun _ as' js =>
      let (hs, ts) := splitLabelTup as' bs js.2
      ((js.1, hs), ts)
termination_by structural as

/-- Extract an optional label from a conditional singleton head of `Tup L`. -/
def splitOptLabel {L : List Ty → Type} {ts : List Ty} (b : Bool) {rest : List (List Ty)} :
    Tup L ((if b then [ts] else []) ++ rest) → Option (L ts) × Tup L rest :=
  Bool.casesOn
    (motive := fun x => Tup L ((if x then [ts] else []) ++ rest) → Option (L ts) × Tup L rest) b
    (fun r => (none, r)) fun xs => (some xs.1, xs.2)

/-- Helper for `mkActTarget` indexed directly on `splitMember? p ts`, avoiding dependent casts. -/
def mkSplitTarget {V : Ty → Type} {L : List Ty → Type} (ts : List Ty)
    (keepT keepF keepDisp : Bool) (sp : Option (Member .bool ts)) :
    Tup L (splitMemberSig ts keepT keepF keepDisp sp) → CTTarget V L ts :=
  Option.casesOn
    (motive := fun o => Tup L (splitMemberSig ts keepT keepF keepDisp o) → CTTarget V L ts) sp
    (fun xs => .keep xs.1)
    fun m js =>
      let (lD?, tfPart) := splitOptLabel keepDisp js
      let (lT?, fPart) := splitOptLabel keepT tfPart
      let (lF?, _) := splitOptLabel keepF fPart
      .split m lT? lF? lD?

/-- Build `CTTarget`s for one block given `act` and its allocated labels `Tup L (actSig ts act)`. -/
def mkActTarget {V : Ty → Type} {L : List Ty → Type} (ts : List Ty) (act : BlockAct) :
    Tup L (actSig ts act) → CTTarget V L ts :=
  BlockAct.casesOn (motive := fun a => Tup L (actSig ts a) → CTTarget V L ts) act
    (fun kb _ =>
      Bool.casesOn (motive := fun b => Tup L (actSig ts (.keep b _)) → CTTarget V L ts) kb
        (fun _ => .dead) fun xs => .keep xs.1)
    (fun p keepT keepF keepDisp _ _ js =>
      mkSplitTarget ts keepT keepF keepDisp (splitMember? p ts) js)

/-- Build `Tup (CTLabel V L rs) sig` without `inline?` (`tryInline = false`). -/
def buildTargets {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List BlockAct) (sig : List (List Ty)) :
    Tup L (threadSig acts sig) → Tup (CTLabel V L rs) sig :=
  List.casesOn
    (motive := fun s => Tup L (threadSig acts s) → Tup (CTLabel V L rs) s) sig (fun _ => ())
    fun ts sig' =>
      List.casesOn
        (motive := fun a => Tup L (threadSig a (ts :: sig')) → Tup (CTLabel V L rs) (ts :: sig'))
        acts
        (fun xs => (CTLabel.noInline (.keep xs.1), buildTargets [] sig' xs.2))
        fun a acts' js =>
          let (headJs, tailJs) := splitLabelTup (actSig ts a) (threadSig acts' sig') js
          (CTLabel.noInline (mkActTarget ts a headJs), buildTargets acts' sig' tailJs)
termination_by structural sig

/-- Concatenate two `Blocks` lists. -/
def blocksAppend {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {s₁ s₂ : List (List Ty)}
    (bs₁ : Blocks V L rs s₁) (bs₂ : Blocks V L rs s₂) : Blocks V L rs (s₁ ++ s₂) :=
  Blocks.casesOn (motive_2 := fun s _ => Blocks V L rs (s ++ s₂)) bs₁ bs₂ fun b rest =>
    .cons b (blocksAppend rest bs₂)
termination_by structural bs₁

/-- Prepend a block conditionally, avoiding dependent list casts. -/
def condConsBlock {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (b : Bool) (blk : Unit → Tup V ts → Expr V L rs) {rest : List (List Ty)}
    (tl : Blocks V L rs rest) : Blocks V L rs ((if b then [ts] else []) ++ rest) :=
  Bool.casesOn (motive := fun x => Blocks V L rs ((if x then [ts] else []) ++ rest)) b
    tl (.cons (blk ()) tl)

/-- Fallback `.hlt` blocks for mismatched plan branches rejected by `validateCTPlan`. -/
def mkHltBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sig : List (List Ty)) : Blocks V L rs sig :=
  List.casesOn (motive := fun s => Blocks V L rs s) sig .nil fun _ sig' =>
    .cons (fun _ => .hlt) (mkHltBlocks sig')
termination_by structural sig

/-- Assemble transformed blocks for a `.splitBool` block (dispatcher, true-arm, false-arm). -/
def mkSplitBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (m : Member .bool ts) (keepDisp keepT keepF : Bool) (lbl : CTLabel V L rs ts)
    (rwT : Tup V (eraseMem m) → Expr V L rs)
    (rwF : Tup V (eraseMem m) → Expr V L rs) :
    Blocks V L rs (splitSig keepDisp keepT keepF ts (eraseMem m)) :=
  condConsBlock keepDisp (fun () xs =>
    CTTarget.casesOn (motive := fun _ => Expr V L rs) lbl.target
      (fun _ => .hlt) .hlt
      fun m' lT? lF? _ =>
        Option.casesOn lT? .hlt fun lT =>
          Option.casesOn lF? .hlt fun lF =>
            let args' := dropTupMem m' (toArgTup xs)
            .jnz (.var (getTupMem m' xs)) (.jump lT args') (.jump lF args'))
    (condConsBlock keepT (fun () => rwT)
      (condConsBlock keepF (fun () => rwF) .nil))

/-- Helper for `rewriteCTBlocks` indexed on `splitMember? p ts`, avoiding dependent casts. -/
def mkSplitCurBlocks {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (keepT keepF keepDisp : Bool) (l : CTLabel V L rs ts)
    (rwId : Tup V ts → Expr V L rs)
    (rwSplit : (m : Member .bool ts) → Bool → Tup V (eraseMem m) → Expr V L rs)
    (sp : Option (Member .bool ts)) :
    Blocks V L rs (splitMemberSig ts keepT keepF keepDisp sp) :=
  Option.casesOn
    (motive := fun o => Blocks V L rs (splitMemberSig ts keepT keepF keepDisp o)) sp
    (.cons rwId .nil)
    fun m => mkSplitBlocks m keepDisp keepT keepF l (rwSplit m true) (rwSplit m false)

mutual
/-- Emit all transformed blocks of a `.group`, structurally recursive on `pbs`. -/
def rewriteCTBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (acts : List BlockAct) (pbs : CTPlanB) {sig : List (List Ty)}
    (bs : Blocks (Arg (CTOptV V)) (CTLabel V L rs) rs sig) :
    Tup (CTLabel V L rs) sig → Blocks V L rs (threadSig acts sig) :=
  Blocks.casesOn
    (motive_2 := fun s _ => Tup (CTLabel V L rs) s → Blocks V L rs (threadSig acts s)) bs
    (fun _ => mkHltBlocks (threadSig acts []))
    fun {ts} {sig'} b rest =>
      List.casesOn
        (motive := fun a =>
          Tup (CTLabel V L rs) (ts :: sig') → Blocks V L rs (threadSig a (ts :: sig'))) acts
        (fun _ => mkHltBlocks (threadSig [] (ts :: sig')))
        fun a acts' =>
          CTPlanB.casesOn
            (motive_2 := fun _ =>
              Tup (CTLabel V L rs) (ts :: sig') →
                Blocks V L rs (threadSig (a :: acts') (ts :: sig')))
            pbs
            (fun _ => mkHltBlocks (threadSig (a :: acts') (ts :: sig')))
            fun pb pbs' xs =>
              let cur : Blocks V L rs (actSig ts a) :=
                BlockAct.casesOn (motive := fun x => Blocks V L rs (actSig ts x)) a
                  (fun kb _ =>
                    Bool.casesOn (motive := fun x => Blocks V L rs (actSig ts (.keep x _))) kb
                      .nil (.cons (fun ys => rewriteCTAux pb (b (toOptArgTup ys))) .nil))
                  (fun p keepT keepF keepDisp _ _ =>
                    mkSplitCurBlocks keepT keepF keepDisp xs.1
                      (fun ys => rewriteCTAux pb (b (toOptArgTup ys)))
                      (fun m bVal ys =>
                        rewriteCTAux pb (b (insertTupMem m (.imm bVal) (toOptArgTup ys))))
                      (splitMember? p ts))
              blocksAppend cur (rewriteCTBlocks acts' pbs' rest xs.2)
termination_by structural pbs

/-- Core verified single-pass PHOAS rewriter (`rewriteCTAux`), structurally recursive. -/
def rewriteCTAux {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (plan : CTPlan)
    (e : Expr (Arg (CTOptV V)) (CTLabel V L rs) rs) : Expr V L rs :=
  CTPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan
    (Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
      (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt) (fun _ _ => .hlt)
      (fun vs => Option.casesOn (toRealArgs? (flattenArgs vs)) .hlt .ret)
      (fun f _ args => Option.casesOn (toRealArgs? (flattenArgs args)) .hlt (.exit f))
      .hlt (fun _ _ => .hlt))
    (fun pk =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun ⟨code, args⟩ k =>
          let args' := flattenArgs args
          match evalThreadLet? code args' with
          | some out => rewriteCTAux pk (k out)
          | none =>
            match toRealArgs? args' with
            | some rargs => .let_ ⟨code, rargs⟩ fun xs => rewriteCTAux pk (k (toOptArgTup xs))
            | none => .hlt)
        (fun sym k => .roAddr sym fun p => rewriteCTAux pk (k (.var (some p))))
        (fun sym k => .fnAddr sym fun p => rewriteCTAux pk (k (.var (some p))))
        (fun t a k =>
          Option.casesOn (toRealArg? (flattenArg a)) .hlt fun ra =>
            .load t ra fun v => rewriteCTAux pk (k (.var (some v))))
        (fun v a k =>
          Option.casesOn (toRealArg? (flattenArg v)) .hlt fun rv =>
            Option.casesOn (toRealArg? (flattenArg a)) .hlt fun ra =>
              .store rv ra (rewriteCTAux pk k))
        (fun f _ _ args k h =>
          Option.casesOn (toRealArgs? (flattenArgs args)) .hlt fun rargs =>
            .call f (hint := h) rargs fun xs => rewriteCTAux pk (k (toOptArgTup xs)))
        (fun tbl _ _ idx args k =>
          Option.casesOn (toRealArg? (flattenArg idx)) .hlt fun ridx =>
            Option.casesOn (toRealArgs? (flattenArgs args)) .hlt fun rargs =>
              .callTable tbl ridx rargs fun xs => rewriteCTAux pk (k (toOptArgTup xs)))
        (fun fn _ _ args k =>
          Option.casesOn (toRealArg? (flattenArg fn)) .hlt fun rfn =>
            Option.casesOn (toRealArgs? (flattenArgs args)) .hlt fun rargs =>
              .callInd rfn rargs fun xs => rewriteCTAux pk (k (toOptArgTup xs)))
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt) (fun _ _ => .hlt)
        (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun pt pe =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt)
        (fun size align _ body k =>
          .stackalloc size align
            (fun p d => rewriteCTAux pt (body (.var (some p)) (CTLabel.noInline (.keep d))))
            (fun xs => rewriteCTAux pe (k (toOptArgTup xs))))
        (fun c t e' =>
          match flattenArg c with
          | .imm true => rewriteCTAux pt t
          | .imm false => rewriteCTAux pe e'
          | .var (some v) => .jnz (.var v) (rewriteCTAux pt t) (rewriteCTAux pe e')
          | .var none => .hlt)
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun tryInl =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun j args => j.emitJump tryInl (flattenArgs args))
        (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun acts pbs pk =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt
        (fun {sig} bodies k =>
          .group (sig := threadSig acts sig)
            (fun Js =>
              let lsNoInl := buildTargets acts sig Js
              let lsBody := attachInlines acts pbs (bodies lsNoInl) lsNoInl
              rewriteCTBlocks acts pbs (bodies lsBody) lsNoInl)
            (fun Js =>
              let lsNoInl := buildTargets acts sig Js
              let lsBody := attachInlines acts pbs (bodies lsNoInl) lsNoInl
              rewriteCTAux pk (k lsBody))))
termination_by structural plan
end

/-! ### Structural plan validator (`validateCTPlan`) -/

/-- Dummy label token for `validateCTPlan`. -/
abbrev ValidL (rs : List Ty) := CTLabel UnitV (fun _ => Unit) rs

/-- Build `ValidL` targets for `validateCTPlan` matching `actSig` / `threadSig`. -/
def validTargets {rs : List Ty} (acts : List BlockAct) (sig : List (List Ty)) :
    Tup (ValidL rs) sig :=
  List.casesOn (motive := fun s => Tup (ValidL rs) s) sig () fun ts sig' =>
    List.casesOn acts (CTLabel.noInline (.keep ()), validTargets [] sig') fun a acts' =>
      let tgt : CTTarget UnitV (fun _ => Unit) ts := match a with
        | .keep true _ => .keep ()
        | .keep false _ => .dead
        | .splitBool p keepT keepF keepDisp _ _ =>
          match splitMember? p ts with
          | none => .keep ()
          | some m =>
            .split m (if keepT then some () else none) (if keepF then some () else none)
              (if keepDisp then some () else none)
      (CTLabel.noInline tgt, validTargets acts' sig')
termination_by structural sig

/-- Check block action invariant (`keepDisp = true → keepT && keepF`). -/
def validateAct (ts : List Ty) (act : BlockAct) : Bool :=
  BlockAct.casesOn act (fun _ _ => true) fun p keepT keepF keepDisp _ _ =>
    Option.casesOn (splitMember? p ts) true fun _ => !keepDisp || (keepT && keepF)

mutual
/-- Validate `CTPlan` structurally and check that every reachable jump is valid (`canEmit` or
self-validated `inline?`). -/
def validateCTPlan {rs : List Ty} (plan : CTPlan)
    (e : Expr (Arg (CTOptV UnitV)) (ValidL rs) rs) : Bool :=
  CTPlan.casesOn (motive_1 := fun _ => Bool) plan
    (Expr.casesOn (motive_1 := fun _ => Bool) e
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
      (fun _ _ => false) (fun _ => true) (fun _ _ _ => true) true (fun _ _ => false))
    (fun pk =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun {dts} op k =>
          Option.casesOn (evalThreadLet? op.code (flattenArgs op.args))
            (validateCTPlan pk (k (toOptArgTup (Tup.units dts))))
            fun out => validateCTPlan pk (k out))
        (fun _ k => validateCTPlan pk (k (.var (some ()))))
        (fun _ k => validateCTPlan pk (k (.var (some ()))))
        (fun _ _ k => validateCTPlan pk (k (.var (some ()))))
        (fun _ _ k => validateCTPlan pk k)
        (fun _ _ bs _ k _ => validateCTPlan pk (k (toOptArgTup (Tup.units bs))))
        (fun _ _ bs _ _ k => validateCTPlan pk (k (toOptArgTup (Tup.units bs))))
        (fun _ _ bs _ k => validateCTPlan pk (k (toOptArgTup (Tup.units bs))))
        (fun _ _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ => false)
        (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false))
    (fun pt pe =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
        (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
        (fun _ _ _ _ _ => false)
        (fun _ _ {ts} body k =>
          validateCTPlan pt (body (.var (some ())) (CTLabel.noInline (.keep ()))) &&
          validateCTPlan pe (k (toOptArgTup (Tup.units ts))))
        (fun c t e' =>
          Arg.casesOn (flattenArg c)
            (fun _ => validateCTPlan pt t && validateCTPlan pe e')
            fun bv => Bool.casesOn bv (validateCTPlan pe e') (validateCTPlan pt t))
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false))
    (fun tryInl =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
        (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
        (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
        (fun j args =>
          let args' := flattenArgs args
          if tryInl then Option.casesOn (j.inline? args') (j.target.canEmit args') fun _ => true
          else j.target.canEmit args')
        (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false))
    (fun acts pbs pk =>
      Expr.casesOn (motive_1 := fun _ => Bool) e
        (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
        (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
        (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
        (fun {sig} bodies k =>
          let lsNoInl := validTargets acts sig
          let lsBody := attachInlines acts pbs (bodies lsNoInl) lsNoInl
          validateCTBlocks acts pbs (bodies lsBody) &&
          validateCTPlan pk (k lsBody)))
termination_by structural plan

/-- Validate block branches under `pbs` matching `emitActBlocks`. -/
def validateCTBlocks {rs : List Ty} (acts : List BlockAct) (pbs : CTPlanB)
    {sig : List (List Ty)} (bs : Blocks (Arg (CTOptV UnitV)) (ValidL rs) rs sig) : Bool :=
  CTPlanB.casesOn (motive_2 := fun _ => Bool) pbs
    (Blocks.casesOn (motive_2 := fun _ _ => Bool) bs (List.casesOn acts true fun _ _ => false)
      fun _ _ => false)
    fun pb pbs' =>
      Blocks.casesOn (motive_2 := fun _ _ => Bool) bs false fun {ts} {_} b rest =>
        List.casesOn acts false fun a acts' =>
          let bodyOk := BlockAct.casesOn a
            (fun kb _ => if kb then validateCTPlan pb (b (toOptArgTup (Tup.units ts))) else true)
            (fun p keepT keepF _ _ _ =>
              Option.casesOn (splitMember? p ts)
                (validateCTPlan pb (b (toOptArgTup (Tup.units ts))))
                fun m =>
                  let argsBase := toOptArgTup (Tup.units (eraseMem m))
                  (!keepT || validateCTPlan pb (b (insertTupMem m (.imm true) argsBase))) &&
                  (!keepF || validateCTPlan pb (b (insertTupMem m (.imm false) argsBase))))
          validateAct ts a && bodyOk && validateCTBlocks acts' pbs' rest
termination_by structural pbs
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
