module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Trie
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas

/-!
# Verified Topological Schedule-Permutation Validator & Rewriter (`SchedulePerm`)

Zero-TCB kernel-checked validator (`checkSchedPerm`) and rewriter (`applySchedPerm`) for
CryptOpt-style `[H1]` straight-line SSA schedule permutations on `TFlat`:

* **Zero search code in TCB:** `SchedulePerm` depends only on core `TFlat` / `WP` / `Module`
  semantics (`0` heuristic, search, `Spill`, `IO`, or target-backend imports).
* **Multi-result total ops & read-only loads:** Permutes any straight-line window of deterministic
  total `.let_` operations (including multi-output `umulw`, `smulw`, `addc`, `subb`, `fshr`,
  `select`, etc.) and `.load` operations after an optional prefix of `skip` statements, remapping
  arbitrary downstream continuations (`tail : TFlat rs`, including stores, branches, and loops).
* **Soundness (`<= std3`, `0` sorry):** `applySchedPerm_sound`, `applySchedPermFunc_sound`,
  `applySchedPermFunc_wf`, and `applySchedPerm_moduleOk` transfer `wp`, `Func.Wf`, `Func.spec`,
  and `ModuleOk` directly to the rescheduled program.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.CryptOpt

open LeanQbe.T

@[expose] public section

/-- Untrusted `[H1]` schedule-permutation certificate over a straight-line SSA window. -/
structure SchedPerm where
  /-- Number of leading straight-line statements (`.let_`, `.load`, `.store`) kept fixed before
  the permuted window. -/
  skip : Nat := 0
  /-- Topological permutation of `0 .. perm.length - 1`: `perm[pos]` is the 0-based index of the
  original window statement placed at position `pos` in the new schedule. -/
  perm : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- Multi-window schedule plan applied sequentially left-to-right. -/
abbrev SchedPlan := List SchedPerm

/-- True iff `OpCode` is deterministic, pure, and total on all operand values (never `False` / UB
and never nondeterministic). Excludes trapping division (`udiv`/`sdiv`/`urem`/`srem`), IEEE float
ops with NaN nondeterminism, and effectful hints (`prefetch`). -/
def OpCode.isTotalDet {as rs : List Ty} : OpCode as rs → Bool
  | .copy _ => true
  | .add t | .sub t | .mul t | .neg t => !t.hasFloat
  | .and _ | .or _ | .xor _ | .not _ | .ternlog _ _ => true
  | .shl t | .lshr t | .ashr t | .rotl t | .rotr t => !t.hasFloat
  | .fshl _ | .fshr _ => true
  | .bswap t => t.bswapOk
  | .clz _ | .cls _ | .rbit _ | .ctz _ | .popcnt _ => true
  | .cmp _ t _ _ => !t.hasFloat
  | .select _ | .blend _ _ _ => true
  | .zext m n | .sext m n => decide (m ≤ n)
  | .trunc m n => decide (n ≤ m)
  | .ofBool _ => true
  | .addc _ | .subb _ | .umulw _ | .smulw _ => true
  | .udiv0 _ | .sdiv0 _ | .urem0 _ | .srem0 _ => true
  | .mkpair _ _ | .unpair _ _ | .bitcast _ _ _ => true
  | .shufd t _ | .shufb t | .alignr t _ | .blendw t _ =>
    decide (t.size ≠ 0) && decide (t.size % 128 = 0)
  | .sha256rnds2 | .sha256msg1 | .sha256msg2 => true
  | _ => false

/-- Permutable straight-line SSA statement with variable operands stored as canonical de Bruijn
levels (`0` = oldest outer parameter). -/
inductive SchedNode where
  | letOp {ts : List Ty} (op : Op K ts) : SchedNode
  | loadOp (t : Ty) (a : Arg K i64) : SchedNode

/-- Result types bound by a `SchedNode`. -/
def SchedNode.outs : SchedNode → List Ty
  | .letOp (ts := ts) _ => ts
  | .loadOp t _ => [t]

/-- Number of values bound by a `SchedNode`. -/
def SchedNode.arity (nd : SchedNode) : Nat :=
  nd.outs.length

/-- Extracted window statement annotated with its starting de Bruijn level in the original body. -/
structure LvlNode where
  origBase : Nat
  node : SchedNode

instance : Inhabited LvlNode where
  default := ⟨0, .loadOp i64 (.imm 0#64)⟩

/-- Convert an operand from de Bruijn index at depth `d` to canonical de Bruijn level `< d`. -/
def argToLvl (d : Nat) {t : Ty} : Arg K t → Option (Arg K t)
  | .var idx => if idx < d then some (.var (d - 1 - idx)) else none
  | .imm c => some (.imm c)

/-- Convert an operand tuple from de Bruijn indices at depth `d` to canonical levels `< d`. -/
def argsToLvl (d : Nat) : {ts : List Ty} → Tup (Arg K) ts → Option (Tup (Arg K) ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match argToLvl d a, argsToLvl d as with
    | some a', some as' => some (a', as')
    | _, _ => none

/-- Extract `count` consecutive total-pure `.let_` or `.load` statements starting at depth `curD`,
returning `(nodes, totalDepth, tail)`. -/
def extractWindow {rs : List Ty} :
    Nat → Nat → TFlat rs → Option (List LvlNode × Nat × TFlat rs)
  | 0, curD, tf => some ([], curD, tf)
  | count + 1, curD, .let_ (ts := ts) op k =>
    if OpCode.isTotalDet op.code then
      match argsToLvl curD op.args with
      | some argsL =>
        match extractWindow count (curD + ts.length) k with
        | some (rest, totD, tail) =>
          some (⟨curD, .letOp ⟨op.code, argsL⟩⟩ :: rest, totD, tail)
        | none => none
      | none => none
    else none
  | count + 1, curD, .load t a k =>
    match argToLvl curD a with
    | some aL =>
      match extractWindow count (curD + 1) k with
      | some (rest, totD, tail) =>
        some (⟨curD, .loadOp t aL⟩ :: rest, totD, tail)
      | none => none
    | none => none
  | _ + 1, _, _ => none

/-- Look up the permuted sequence of `LvlNode`s by 0-based window index. -/
def selectNodes (nodes : List LvlNode) : List Nat → Option (List LvlNode)
  | [] => some []
  | i :: is =>
    match listGet? nodes i, selectNodes nodes is with
    | some nd, some rest => some (nd :: rest)
    | _, _ => none

/-- Insert `count` contiguous level mappings `(origBase + s) <-> (newBase + s)` into
`(fwd, inv)`. -/
def insertSpanMaps : Nat → Nat → Nat → Trie Nat × Trie Nat → Trie Nat × Trie Nat
  | 0, _, _, acc => acc
  | s + 1, origB, newB, (fwd, inv) =>
    insertSpanMaps s (origB + 1) (newB + 1) (fwd.insert origB newB, inv.insert newB origB)

/-- Populate `(fwdMap, invMap)` over `[0, d₀)` (identity) and `permNodes` starting at `d₀`. -/
def buildLevelMaps (d₀ : Nat) (permNodes : List LvlNode) : Trie Nat × Trie Nat :=
  let init := insertSpanMaps d₀ 0 0 (.empty, .empty)
  let rec go (curD : Nat) (nds : List LvlNode) (acc : Trie Nat × Trie Nat) :
      Trie Nat × Trie Nat :=
    match nds with
    | [] => acc
    | nd :: rest =>
      let ar := nd.node.arity
      go (curD + ar) rest (insertSpanMaps ar nd.origBase curD acc)
  go d₀ permNodes init

/-- Check that `perm` is a duplicate-free permutation of `0 .. k - 1`. -/
def checkPermIndices (k : Nat) (perm : List Nat) : Bool :=
  (perm.length == k) && listNodup perm && perm.all (· < k) &&
    (List.range k).all (fun i => perm.contains i)

/-- Check that `fwdMap` fixes every outer level `0 ≤ l < d₀`. -/
def checkOuterId (d₀ : Nat) (fwdMap : Trie Nat) : Bool :=
  (List.range d₀).all fun l => fwdMap.find? l == some l

/-- Check that `fwdMap` and `invMap` form inverse bijections on `0 .. totD - 1`. -/
def checkBijection (totD : Nat) (fwdMap invMap : Trie Nat) : Bool :=
  (List.range totD).all fun l =>
    match fwdMap.find? l with
    | some l' => (l' < totD) && (invMap.find? l' == some l)
    | none => false

/-- Check that `fwdMap` maps `[nd.origBase, nd.origBase + ar)` onto `[newD, newD + ar)`. -/
def checkNodePlacement (totD : Nat) (fwdMap : Trie Nat) (newD : Nat) (nd : LvlNode) : Bool :=
  let ar := nd.node.arity
  (newD + ar ≤ totD) &&
    (List.range ar).all fun s =>
      (nd.origBase + s < totD) && (fwdMap.find? (nd.origBase + s) == some (newD + s))

/-- Remap a level-form operand to its new de Bruijn index at emission depth `newD`, checking
that its mapped level `newLvl` precedes `newD` (topological dependency check!). -/
def argFromLvl (totD : Nat) (fwdMap : Trie Nat) (newD : Nat) {t : Ty} :
    Arg K t → Option (Arg K t)
  | .var origLvl =>
    if origLvl < totD then
      match fwdMap.find? origLvl with
      | some newLvl => if newLvl < newD then some (.var (newD - 1 - newLvl)) else none
      | none => none
    else none
  | .imm c => some (.imm c)

/-- Remap a level-form operand tuple to new de Bruijn indices at depth `newD`. -/
def argsFromLvl (totD : Nat) (fwdMap : Trie Nat) (newD : Nat) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup (Arg K) ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match argFromLvl totD fwdMap newD a, argsFromLvl totD fwdMap newD as with
    | some a', some as' => some (a', as')
    | _, _ => none

/-- Remap an operand inside `tail` at local binder offset `extra` above the window depth `totD`. -/
def remapTailArg (totD : Nat) (fwdMap : Trie Nat) (extra : Nat) {t : Ty} :
    Arg K t → Option (Arg K t)
  | .var idx =>
    if idx < extra then some (.var idx)
    else
      let rel := idx - extra
      if rel < totD then
        let origLvl := totD - 1 - rel
        match fwdMap.find? origLvl with
        | some newLvl =>
          if newLvl < totD then some (.var (extra + (totD - 1 - newLvl))) else none
        | none => none
      else none
  | .imm c => some (.imm c)

/-- Remap a tuple of operands inside `tail` at local binder offset `extra`. -/
def remapTailArgs (totD : Nat) (fwdMap : Trie Nat) (extra : Nat) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup (Arg K) ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match remapTailArg totD fwdMap extra a, remapTailArgs totD fwdMap extra as with
    | some a', some as' => some (a', as')
    | _, _ => none

mutual
/-- Remap free window references across an arbitrary continuation `TFlat rs`. -/
def remapTail {rs : List Ty} (totD : Nat) (fwdMap : Trie Nat) (extra : Nat) :
    TFlat rs → Option (TFlat rs)
  | .let_ (ts := ts) op k =>
    match remapTailArgs totD fwdMap extra op.args,
          remapTail totD fwdMap (extra + ts.length) k with
    | some args', some k' => some (.let_ ⟨op.code, args'⟩ k')
    | _, _ => none
  | .load t a k =>
    match remapTailArg totD fwdMap extra a, remapTail totD fwdMap (extra + 1) k with
    | some a', some k' => some (.load t a' k')
    | _, _ => none
  | .store v a k =>
    match remapTailArg totD fwdMap extra v,
          remapTailArg totD fwdMap extra a,
          remapTail totD fwdMap extra k with
    | some v', some a', some k' => some (.store v' a' k')
    | _, _, _ => none
  | .call f bs (hint := h) args k =>
    match remapTailArgs totD fwdMap extra args,
          remapTail totD fwdMap (extra + bs.length) k with
    | some args', some k' => some (.call f bs (hint := h) args' k')
    | _, _ => none
  | .jnz c t e =>
    match remapTailArg totD fwdMap extra c,
          remapTail totD fwdMap extra t,
          remapTail totD fwdMap extra e with
    | some c', some t', some e' => some (.jnz c' t' e')
    | _, _, _ => none
  | .jump j args =>
    match remapTailArgs totD fwdMap extra args with
    | some args' => some (.jump j args')
    | none => none
  | .ret vs =>
    match remapTailArgs totD fwdMap extra vs with
    | some vs' => some (.ret vs')
    | none => none
  | .exit f args =>
    match remapTailArgs totD fwdMap extra args with
    | some args' => some (.exit f args')
    | none => none
  | .hlt => some .hlt
  | .group bodies k =>
    match remapTailB totD fwdMap extra bodies, remapTail totD fwdMap extra k with
    | some bodies', some k' => some (.group bodies' k')
    | _, _ => none
  | _ => none

/-- Block-list companion of `remapTail`. -/
def remapTailB {rs : List Ty} (totD : Nat) (fwdMap : Trie Nat) (extra : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Option (TBlocks rs sig)
  | _, .nil => some .nil
  | _, .cons (ts := ts) b bs =>
    match remapTail totD fwdMap (extra + ts.length) b, remapTailB totD fwdMap extra bs with
    | some b', some bs' => some (.cons b' bs')
    | _, _ => none
end

/-- Emit `permNodes` sequentially starting at `newD`, checking topological operand availability
and level placement at every step, and terminating with `tail'` at `newD == totD`. -/
def emitPermNodes {rs : List Ty} (totD : Nat) (fwdMap : Trie Nat) :
    Nat → List LvlNode → TFlat rs → Option (TFlat rs)
  | newD, [], tail' =>
    if newD == totD then some tail' else none
  | newD, nd :: rest, tail' =>
    if checkNodePlacement totD fwdMap newD nd then
      match nd.node with
      | .letOp (ts := ts) op =>
        match argsFromLvl totD fwdMap newD op.args,
              emitPermNodes totD fwdMap (newD + ts.length) rest tail' with
        | some args', some k' => some (.let_ ⟨op.code, args'⟩ k')
        | _, _ => none
      | .loadOp t a =>
        match argFromLvl totD fwdMap newD a,
              emitPermNodes totD fwdMap (newD + 1) rest tail' with
        | some a', some k' => some (.load t a' k')
        | _, _ => none
    else none

/-- Validate and rewrite a window of `perm.length` straight-line nodes starting right at `tf`
(at outer variable depth `d₀`). Returns `none` if any safety or topological check fails. -/
def rewriteWindow? (d₀ : Nat) (perm : List Nat) {rs : List Ty} (tf : TFlat rs) :
    Option (TFlat rs) :=
  match extractWindow perm.length d₀ tf with
  | none => none
  | some (nodes, totD, tail) =>
    if checkPermIndices nodes.length perm && decide (d₀ ≤ totD) then
      match selectNodes nodes perm with
      | none => none
      | some permNodes =>
        let (fwdMap, invMap) := buildLevelMaps d₀ permNodes
        if checkOuterId d₀ fwdMap && checkBijection totD fwdMap invMap then
          match remapTail totD fwdMap 0 tail with
          | none => none
          | some tail' => emitPermNodes totD fwdMap d₀ permNodes tail'
        else none
    else none

/-- Step past `skip` leading straight-line statements (`.let_`, `.load`, `.store`) and apply
`rewriteWindow?` to the target window. -/
def rewriteSchedPermAt? : Nat → Nat → List Nat → {rs : List Ty} → TFlat rs → Option (TFlat rs)
  | d₀, 0, perm, _, tf => rewriteWindow? d₀ perm tf
  | d₀, skip + 1, perm, _, .let_ (ts := ts) op k =>
    match rewriteSchedPermAt? (d₀ + ts.length) skip perm k with
    | some k' => some (.let_ op k')
    | none => none
  | d₀, skip + 1, perm, _, .load t a k =>
    match rewriteSchedPermAt? (d₀ + 1) skip perm k with
    | some k' => some (.load t a k')
    | none => none
  | d₀, skip + 1, perm, _, .store v a k =>
    match rewriteSchedPermAt? d₀ skip perm k with
    | some k' => some (.store v a k')
    | none => none
  | _, _ + 1, _, _, _ => none

/-- Pure kernel-checked validator for an untrusted `[H1]` `SchedPerm` certificate on `tf`
under parameter signature `as` (`O(k log k)` boolean check). -/
def checkSchedPerm (as : List Ty) (sh : SchedPerm) {rs : List Ty} (tf : TFlat rs) : Bool :=
  match rewriteSchedPermAt? as.length sh.skip sh.perm tf with
  | some tf' => tf'.wfCheck (pushTypes as []) []
  | none => false

/-- Sound straight-line SSA schedule rewriter on `TFlat rs`: applies `sh` when validated by
`checkSchedPerm`, otherwise returns `tf` unchanged. -/
def applySchedPerm (as : List Ty) (sh : SchedPerm) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  match rewriteSchedPermAt? as.length sh.skip sh.perm tf with
  | some tf' => if tf'.wfCheck (pushTypes as []) [] then tf' else tf
  | none => tf

/-- Validate a `SchedPerm` on a first-order `TFlatFn`. -/
def checkSchedPermFn (sh : SchedPerm) (f : TFlatFn) : Bool :=
  checkSchedPerm f.as sh f.body

/-- Apply a validated `SchedPerm` to a first-order `TFlatFn`. -/
def applySchedPermFn (sh : SchedPerm) (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, applySchedPerm f.as sh f.body⟩

/-- Apply a validated `SchedPerm` to a closed PHOAS `Func as rs` via `reifyFunc`/`denoteFunc`. -/
def applySchedPermFunc {as rs : List Ty} (sh : SchedPerm) (f : Func as rs) : Func as rs :=
  denoteFunc (applySchedPerm as sh (reifyFunc f))

/-- Apply a validated `SchedPerm` to a PHOAS `Fn`. -/
def applySchedPermPhoasFn (sh : SchedPerm) (fn : Fn) : Fn :=
  ⟨fn.name, fn.as, fn.rs, applySchedPermFunc sh fn.body⟩

/-- Validate every window step in a multi-window `SchedPlan`. -/
def checkSchedPlan (as : List Ty) (plan : SchedPlan) {rs : List Ty} (tf : TFlat rs) : Bool :=
  match plan with
  | [] => tf.wfCheck (pushTypes as []) []
  | sh :: rest => checkSchedPerm as sh tf && checkSchedPlan as rest (applySchedPerm as sh tf)

/-- Apply a multi-window `SchedPlan` sequentially. -/
def applySchedPlan (as : List Ty) (plan : SchedPlan) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  plan.foldl (fun cur sh => applySchedPerm as sh cur) tf

/-- Level-indexed typed lookup in runtime environment `vs` (`0` = oldest entry at tail). -/
def lookupLvl {V : Ty → Type} (vs : List ((t : Ty) × V t)) (t : Ty) (lvl : Nat) :
    Option (V t) :=
  if lvl < vs.length then lookupV vs t (vs.length - 1 - lvl) else none

/-- Denote a level-form operand against runtime environment `vs`. -/
def denoteArgLvl {V : Ty → Type} (vs : List ((t : Ty) × V t)) {t : Ty} :
    Arg K t → Option (Arg V t)
  | .var lvl => match lookupLvl vs t lvl with | some v => some (.var v) | none => none
  | .imm c => some (.imm c)

/-- Denote a level-form operand tuple against runtime environment `vs`. -/
def denoteArgsLvl {V : Ty → Type} (vs : List ((t : Ty) × V t)) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup (Arg V) ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match denoteArgLvl vs a, denoteArgsLvl vs as with
    | some a', some as' => some (a', as')
    | _, _ => none

end

/-! ## Soundness Proofs (`<= std3`, `0` sorry, `0` search code in TCB) -/

public section

private def evalTotalDet : {as rs : List Ty} → OpCode as rs → Tup Val as → Option (Tup Val rs)
  | _, _, .copy _, (a, ()) => some (a, ())
  | _, _, .add t, (a, b, ()) =>
    if t.hasFloat then none else some (lift2 (· + ·) (· ^^ ·) t a b, ())
  | _, _, .sub t, (a, b, ()) =>
    if t.hasFloat then none else some (lift2 (· - ·) (· ^^ ·) t a b, ())
  | _, _, .mul t, (a, b, ()) =>
    if t.hasFloat then none else some (lift2 (· * ·) (· && ·) t a b, ())
  | _, _, .neg t, (a, ()) => if t.hasFloat then none else some (lift1 (- ·) id t a, ())
  | _, _, .and t, (a, b, ()) => some (lift2 (· &&& ·) (· && ·) t a b, ())
  | _, _, .or t, (a, b, ()) => some (lift2 (· ||| ·) (· || ·) t a b, ())
  | _, _, .xor t, (a, b, ()) => some (lift2 (· ^^^ ·) (· ^^ ·) t a b, ())
  | _, _, .not t, (a, ()) => some (lift1 (~~~ ·) (! ·) t a, ())
  | _, _, .ternlog t imm, (a, b, c, ()) =>
    some (lift3 (fun x y z => ternaryLogic x y z imm)
      (fun x y z => ternaryLogicBool x y z imm) t a b c, ())
  | _, _, .shl t, (a, b, ()) =>
    if t.hasFloat then none
    else some (lift2 (fun {n} x y => x <<< (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .lshr t, (a, b, ()) =>
    if t.hasFloat then none
    else some (lift2 (fun {n} x y => x >>> (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .ashr t, (a, b, ()) =>
    if t.hasFloat then none
    else some (lift2 (fun {n} x y => x.sshiftRight (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .rotl t, (a, b, ()) =>
    if t.hasFloat then none
    else some (lift2 (fun {n} x y => x.rotateLeft (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .rotr t, (a, b, ()) =>
    if t.hasFloat then none
    else some (lift2 (fun {n} x y => x.rotateRight (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .fshl n, (a, b, c, ()) => some ((((a ++ b) <<< (c.toNat % n)).extractLsb' n n), ())
  | _, _, .fshr n, (a, b, c, ()) => some ((((a ++ b) >>> (c.toNat % n)).extractLsb' 0 n), ())
  | _, _, .bswap t, (a, ()) => if !t.bswapOk then none else some (lift1 bswapBits id t a, ())
  | _, _, .clz _, (a, ()) => some (a.clz, ())
  | _, _, .cls n, (a, ()) => some ((if a.msb then (~~~a).clz else a.clz) - 1#n, ())
  | _, _, .rbit _, (a, ()) => some (a.reverse, ())
  | _, _, .ctz _, (a, ()) => some (a.reverse.clz, ())
  | _, _, .popcnt _, (a, ()) => some (a.cpop, ())
  | _, _, .cmp o t _ rfl, (a, b, ()) =>
    if t.hasFloat then none else some (liftCmp o.evalBits o.evalBool t a b, ())
  | _, _, .select _, (c, a, b, ()) => some (if c then a else b, ())
  | _, _, .blend t _ rfl, (c, a, b, ()) => some (blendV t c a b, ())
  | _, _, .zext m n, (a, ()) => if m ≤ n then some (a.setWidth n, ()) else none
  | _, _, .sext m n, (a, ()) => if m ≤ n then some (a.signExtend n, ()) else none
  | _, _, .trunc m n, (a, ()) => if n ≤ m then some (a.setWidth n, ()) else none
  | _, _, .ofBool n, (c, ()) => some (BitVec.ofNat n c.toNat, ())
  | _, _, .addc n, (a, b, c, ()) =>
    some (a + b + BitVec.ofNat n c.toNat, decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat), ())
  | _, _, .subb n, (a, b, c, ()) =>
    some (a - b - BitVec.ofNat n c.toNat, decide (a.toNat < b.toNat + c.toNat), ())
  | _, _, .umulw n, (a, b, ()) =>
    some (a * b, BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n), ())
  | _, _, .smulw n, (a, b, ()) =>
    some (a * b, (BitVec.ofInt (n + n) (a.toInt * b.toInt)).extractLsb' n n, ())
  | _, _, .udiv0 _, (a, b, ()) => some (if b = 0 then 0 else a / b, ())
  | _, _, .sdiv0 _, (a, b, ()) => some (if b = 0 then 0 else a.sdiv b, ())
  | _, _, .urem0 _, (a, b, ()) => some (a % b, ())
  | _, _, .srem0 _, (a, b, ()) => some (a.srem b, ())
  | _, _, .mkpair _ _, (a, b, ()) => some ((a, b), ())
  | _, _, .unpair _ _, (p, ()) => some (p.1, p.2, ())
  | _, _, .bitcast t u h, (a, ()) => some (ofBits u ((toBits t a).cast h), ())
  | _, _, .shufd t imm, (a, ()) =>
    if t.size ≠ 0 ∧ t.size % 128 = 0 then
      some (ofBits t (shuffleDwords (toBits t a) imm), ())
    else none
  | _, _, .shufb t, (a, m, ()) =>
    if t.size ≠ 0 ∧ t.size % 128 = 0 then
      some (ofBits t (shuffleBytes (toBits t a) (toBits t m)), ())
    else none
  | _, _, .alignr t imm, (hi, lo, ()) =>
    if t.size ≠ 0 ∧ t.size % 128 = 0 then
      some (ofBits t (alignBytes (toBits t hi) (toBits t lo) imm), ())
    else none
  | _, _, .blendw t imm, (a, b, ()) =>
    if t.size ≠ 0 ∧ t.size % 128 = 0 then
      some (ofBits t (blendWords (toBits t a) (toBits t b) imm), ())
    else none
  | _, _, .sha256rnds2, (cdgh, abef, wk, ()) =>
    some (ofBits v4i32
      (Sha256.rounds2 (toBits v4i32 cdgh) (toBits v4i32 abef) (toBits v4i32 wk)), ())
  | _, _, .sha256msg1, (w0123, w4, ()) =>
    some (ofBits v4i32 (Sha256.msg1 (toBits v4i32 w0123) (toBits v4i32 w4)), ())
  | _, _, .sha256msg2, (sums, w, ()) =>
    some (ofBits v4i32 (Sha256.msg2 (toBits v4i32 sums) (toBits v4i32 w)), ())
  | _, _, _, _ => none

private theorem opCode_wp_totalDet_aux {as rs : List Ty} (code : OpCode as rs)
    (h : OpCode.isTotalDet code = true) (args : Tup Val as) :
    ∃ res : Tup Val rs, evalTotalDet code args = some res ∧
      ∀ post : Tup Val rs → Prop, code.wp args post ↔ post res := by
  cases code <;>
    (try cases ‹_ = Ty.mask _›) <;>
    dsimp only [OpCode.isTotalDet] at h <;>
    (try contradiction)
  all_goals
    try obtain ⟨_, _, _, ⟨⟩⟩ := args
    try obtain ⟨_, _, ⟨⟩⟩ := args
    try obtain ⟨_, ⟨⟩⟩ := args
    try obtain ⟨⟩ := args
    dsimp only [evalTotalDet, OpCode.wp]
  all_goals
    first
      | refine ⟨_, rfl, fun _ => Iff.rfl⟩
      | (simp only [Bool.not_eq_true'] at h
         simp only [h, Bool.false_eq_true, ↓reduceIte]
         refine ⟨_, rfl, fun _ => Iff.rfl⟩)
      | (simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
         refine ⟨_, rfl, fun _ => Iff.rfl⟩)
      | (have hle := of_decide_eq_true h
         simp only [hle, ↓reduceIte]
         refine ⟨_, rfl, fun _ => Iff.rfl⟩)
      | (simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq] at h
         rcases h with ⟨h1, h2⟩
         simp only [ne_eq, h1, h2, not_false_eq_true, and_self, ↓reduceIte]
         refine ⟨_, rfl, fun _ => Iff.rfl⟩)
      | (simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq] at h
         rcases h with ⟨h1, h2⟩
         simp only [simd128Ok, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, h1, h2,
           not_false_eq_true, and_self, ↓reduceIte]
         refine ⟨_, rfl, fun _ => Iff.rfl⟩)

private theorem opCode_wp_totalDet_iff {as rs : List Ty} (code : OpCode as rs)
    (h : OpCode.isTotalDet code = true) (args : Tup Val as) :
    ∃ res : Tup Val rs, ∀ post : Tup Val rs → Prop, code.wp args post ↔ post res := by
  obtain ⟨res, _, hiff⟩ := opCode_wp_totalDet_aux code h args
  exact ⟨res, hiff⟩

private theorem pushTup_eq_append {α : Type} {f : α → Type} :
    {as : List α} → (xs : Tup f as) → (acc : List ((a : α) × f a)) →
    pushTup xs acc = pushTup xs [] ++ acc
  | [], (), _ => rfl
  | _ :: _, (x, xs), acc => by
    dsimp only [pushTup]
    rw [pushTup_eq_append xs (⟨_, x⟩ :: acc), pushTup_eq_append xs [⟨_, x⟩], List.append_assoc]
    rfl

private theorem listGet?_append_left {α : Type} :
    ∀ (pfx acc : List α) (i : Nat), i < pfx.length → listGet? (pfx ++ acc) i = listGet? pfx i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, acc, i + 1, hi =>
    listGet?_append_left rest acc i (Nat.lt_of_succ_lt_succ hi)

private theorem listGet?_append_right {α : Type} :
    ∀ (pfx acc : List α) (i : Nat), listGet? (pfx ++ acc) (pfx.length + i) = listGet? acc i
  | [], acc, i => by simp
  | _ :: rest, acc, i => by
    show listGet? (_ :: (rest ++ acc)) ((rest.length + 1) + i) = listGet? acc i
    rw [show (rest.length + 1) + i = (rest.length + i) + 1 by omega]
    exact listGet?_append_right rest acc i

private theorem lookupV_append_left {V : Ty → Type} (pfx acc : List ((t : Ty) × V t))
    (t : Ty) {i : Nat} (hi : i < pfx.length) :
    lookupV (pfx ++ acc) t i = lookupV pfx t i := by
  dsimp only [lookupV]; rw [listGet?_append_left pfx acc i hi]

private theorem lookupV_append_right {V : Ty → Type} (pfx acc : List ((t : Ty) × V t))
    (t : Ty) (i : Nat) :
    lookupV (pfx ++ acc) t (pfx.length + i) = lookupV acc t i := by
  dsimp only [lookupV]; rw [listGet?_append_right pfx acc i]

private theorem lookupLvl_append_right {V : Ty → Type} (pfx acc : List ((t : Ty) × V t))
    (t : Ty) {lvl : Nat} (hlvl : lvl < acc.length) :
    lookupLvl (pfx ++ acc) t lvl = lookupLvl acc t lvl := by
  dsimp only [lookupLvl]
  have hlt : lvl < (pfx ++ acc).length := by rw [List.length_append]; omega
  simp only [hlt, hlvl, ↓reduceIte]
  have hidx : (pfx ++ acc).length - 1 - lvl = pfx.length + (acc.length - 1 - lvl) := by
    rw [List.length_append]; omega
  rw [hidx, lookupV_append_right]

private theorem lookupLvl_append_left {V : Ty → Type} (pfx acc : List ((t : Ty) × V t))
    (t : Ty) {s : Nat} (hs : s < pfx.length) :
    lookupLvl (pfx ++ acc) t (acc.length + s) = lookupLvl pfx t s := by
  dsimp only [lookupLvl]
  have hlt : acc.length + s < (pfx ++ acc).length := by rw [List.length_append]; omega
  simp only [hlt, hs, ↓reduceIte]
  have hidx : (pfx ++ acc).length - 1 - (acc.length + s) = pfx.length - 1 - s := by
    rw [List.length_append]; omega
  rw [hidx, lookupV_append_left _ _ _ (by omega)]

private theorem denoteArg_toLvl {V : Ty → Type} (vs : List ((t : Ty) × V t))
    {t : Ty} {a aL : Arg K t} (h : argToLvl vs.length a = some aL) :
    denoteArgLvl vs aL = denoteArg vs a := by
  cases a with
  | imm c =>
    dsimp only [argToLvl] at h; cases h; rfl
  | var idx =>
    let i : Nat := idx
    dsimp only [argToLvl] at h
    by_cases hlt : i < vs.length
    · change (if i < vs.length then some (Arg.var (vs.length - 1 - i)) else none) = some aL at h
      simp only [hlt, ↓reduceIte] at h
      cases h
      dsimp only [denoteArgLvl, denoteArg, lookupLvl]
      have hl : vs.length - 1 - i < vs.length := by omega
      have hinv : vs.length - 1 - (vs.length - 1 - i) = i := by omega
      change (match if vs.length - 1 - i < vs.length then
          lookupV vs t (vs.length - 1 - (vs.length - 1 - i)) else none with
        | some v => some (Arg.var v) | none => none) =
        (match lookupV vs t i with | some v => some (Arg.var v) | none => none)
      simp only [hl, ↓reduceIte, hinv]
    · change (if i < vs.length then some (Arg.var (vs.length - 1 - i)) else none) = some aL at h
      simp only [hlt, ↓reduceIte] at h; contradiction

private theorem denoteArgs_toLvl {V : Ty → Type} (vs : List ((t : Ty) × V t)) :
    {ts : List Ty} → {as asL : Tup (Arg K) ts} →
    argsToLvl vs.length as = some asL →
    denoteArgsLvl vs asL = denoteArgs vs as
  | [], (), (), _ => rfl
  | _ :: _, (a, as), _, h => by
    dsimp only [argsToLvl] at h
    cases ha : argToLvl vs.length a <;> rw [ha] at h
    · contradiction
    cases has : argsToLvl vs.length as <;> rw [has] at h
    · contradiction
    cases h
    dsimp only [denoteArgsLvl, denoteArgs]
    rw [denoteArg_toLvl (V := V) vs ha, denoteArgs_toLvl (V := V) vs has]
    cases denoteArg vs a <;> cases denoteArgs vs as <;> rfl

private def argLvlsLt (bound : Nat) {t : Ty} : Arg K t → Prop
  | .var lvl => (lvl : Nat) < bound
  | .imm _ => True

private def argsLvlsLt (bound : Nat) : {ts : List Ty} → Tup (Arg K) ts → Prop
  | [], () => True
  | _ :: _, (a, as) => argLvlsLt bound a ∧ argsLvlsLt bound as

private theorem argsLvlsLt_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    {ts : List Ty} → {as : Tup (Arg K) ts} → argsLvlsLt d₁ as → argsLvlsLt d₂ as
  | [], (), _ => trivial
  | _ :: _, (a, as), ⟨ha, has⟩ => by
    refine ⟨?_, argsLvlsLt_mono hle has⟩
    cases a with
    | imm _ => trivial
    | var l => exact Nat.lt_of_lt_of_le ha hle

private theorem argLvlsLt_of_toLvl {d : Nat} {t : Ty} {a aL : Arg K t}
    (h : argToLvl d a = some aL) : argLvlsLt d aL := by
  cases a with
  | imm _ => dsimp only [argToLvl] at h; cases h; trivial
  | var idx =>
    let i : Nat := idx
    dsimp only [argToLvl] at h
    by_cases hlt : i < d
    · change (if i < d then some (Arg.var (d - 1 - i)) else none) = some aL at h
      simp only [hlt, ↓reduceIte] at h; cases h
      show d - 1 - i < d; omega
    · change (if i < d then some (Arg.var (d - 1 - i)) else none) = some aL at h
      simp only [hlt, ↓reduceIte] at h; contradiction

private theorem argsLvlsLt_of_toLvl {d : Nat} :
    {ts : List Ty} → {as asL : Tup (Arg K) ts} →
    argsToLvl d as = some asL → argsLvlsLt d asL
  | [], (), (), _ => trivial
  | _ :: _, (a, as), _, h => by
    dsimp only [argsToLvl] at h
    cases ha : argToLvl d a <;> rw [ha] at h; · contradiction
    cases has : argsToLvl d as <;> rw [has] at h; · contradiction
    cases h
    exact ⟨argLvlsLt_of_toLvl ha, argsLvlsLt_of_toLvl has⟩

private theorem denoteArgLvl_append_right {V : Ty → Type}
    (pfx acc : List ((t : Ty) × V t)) {t : Ty} {a : Arg K t}
    (hlt : argLvlsLt acc.length a) :
    denoteArgLvl (pfx ++ acc) a = denoteArgLvl acc a := by
  cases a with
  | imm _ => rfl
  | var lvl =>
    dsimp only [denoteArgLvl]
    rw [lookupLvl_append_right pfx acc t hlt]

private theorem denoteArgsLvl_append_right {V : Ty → Type}
    (pfx acc : List ((t : Ty) × V t)) :
    {ts : List Ty} → {as : Tup (Arg K) ts} →
    argsLvlsLt acc.length as →
    denoteArgsLvl (pfx ++ acc) as = denoteArgsLvl acc as
  | [], (), _ => rfl
  | _ :: _, (a, as), ⟨ha, has⟩ => by
    dsimp only [denoteArgsLvl]
    rw [denoteArgLvl_append_right pfx acc ha, denoteArgsLvl_append_right pfx acc has]

/-- Semantic witness for a single extracted `LvlNode` evaluated in memory `m` and completed
original environment `vs`. -/
private def NodeEvalOk (m : Mem 64) (vs : List ((t : Ty) × Val t)) (nd : LvlNode) : Prop :=
  match nd.node with
  | .letOp (ts := ts) op =>
    ∃ (argsVal : Tup (Arg Val) _) (res : Tup Val ts),
      denoteArgsLvl vs op.args = some argsVal ∧
      (∀ post : Tup Val ts → Prop, op.code.wp (vals argsVal) post ↔ post res) ∧
      (∀ (t : Ty) (s : Nat), s < ts.length →
        lookupLvl vs t (nd.origBase + s) = lookupLvl (pushTup res []) t s)
  | .loadOp t a =>
    ∃ (aVal : Arg Val i64) (v : Val t),
      denoteArgLvl vs a = some aVal ∧
      loadVal m t aVal.val = some v ∧
      (∀ (u : Ty), lookupLvl vs u nd.origBase = lookupLvl [⟨t, v⟩] u 0)

private theorem nodeEvalOk_append (m : Mem 64) (pfx acc : List ((t : Ty) × Val t))
    {nd : LvlNode} (hb : nd.origBase + nd.node.arity ≤ acc.length)
    (hlv : match nd.node with
      | .letOp op => argsLvlsLt acc.length op.args
      | .loadOp _ a => argLvlsLt acc.length a)
    (hok : NodeEvalOk m acc nd) :
    NodeEvalOk m (pfx ++ acc) nd := by
  rcases nd with ⟨ob, node⟩
  cases node with
  | @letOp ts op =>
    dsimp only [NodeEvalOk, SchedNode.arity, SchedNode.outs] at hb hlv hok ⊢
    rcases hok with ⟨argsVal, res, hda, hwp, houts⟩
    refine ⟨argsVal, res, ?_, hwp, fun t s hs => ?_⟩
    · rw [denoteArgsLvl_append_right pfx acc hlv]; exact hda
    · rw [lookupLvl_append_right pfx acc t (by omega)]; exact houts t s hs
  | loadOp t a =>
    dsimp only [NodeEvalOk, SchedNode.arity, SchedNode.outs, List.length] at hb hlv hok ⊢
    rcases hok with ⟨aVal, v, hda, hld, hout⟩
    refine ⟨aVal, v, ?_, hld, fun u => ?_⟩
    · rw [denoteArgLvl_append_right pfx acc hlv]; exact hda
    · rw [lookupLvl_append_right pfx acc u (by omega)]; exact hout u

private theorem extractWindow_peel {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {ls : List ((ts : List Ty) × Cont ts)} :
    ∀ (count : Nat) (vs₀ : List ((t : Ty) × Val t)) (tf : TFlat rs)
      (nodes : List LvlNode) (totD : Nat) (tail : TFlat rs),
    extractWindow count vs₀.length tf = some (nodes, totD, tail) →
    wp Γ Q X (denote Val Cont tf vs₀ ls) m →
    ∃ pfx : List ((t : Ty) × Val t),
      (pfx ++ vs₀).length = totD ∧
      (∀ nd ∈ nodes, NodeEvalOk m (pfx ++ vs₀) nd) ∧
      wp Γ Q X (denote Val Cont tail (pfx ++ vs₀) ls) m
  | 0, vs₀, tf, nodes, totD, tail, hex, hwp => by
    dsimp only [extractWindow] at hex
    cases hex
    refine ⟨[], by simp, ?_, by simpa using hwp⟩
    intro _ hm; cases hm
  | count + 1, vs₀, .let_ (ts := ts) op k, nodes, totD, tail, hex, hwp => by
    dsimp only [extractWindow] at hex
    cases hdet : OpCode.isTotalDet op.code <;> rw [hdet] at hex
    · simp at hex
    simp only [↓reduceIte] at hex
    cases haL : argsToLvl vs₀.length op.args <;> rw [haL] at hex
    · contradiction
    rename_i argsL
    cases hrec : extractWindow count (vs₀.length + ts.length) k <;> rw [hrec] at hex
    · contradiction
    rename_i r
    rcases r with ⟨rest, totD', tail'⟩
    cases hex
    dsimp only [denote] at hwp
    cases hda : denoteArgs vs₀ op.args <;> rw [hda] at hwp
    · exact False.elim hwp
    rename_i argsVal
    dsimp only [wp, Op.wp] at hwp
    obtain ⟨res, hiff⟩ := opCode_wp_totalDet_iff op.code hdet (vals argsVal)
    have hk : wp Γ Q X (denote Val Cont k (pushTup res vs₀) ls) m := (hiff _).mp hwp
    have hlen1 : (pushTup res vs₀).length = vs₀.length + ts.length := pushTup_length res vs₀
    rw [← hlen1] at hrec
    obtain ⟨pfx, htot, hrest, htail⟩ :=
      extractWindow_peel count (pushTup res vs₀) k rest totD tail hrec hk
    let pfx1 := pushTup res []
    have hpfx1_len : pfx1.length = ts.length := by
      have := pushTup_length res ([] : List ((t : Ty) × Val t)); simpa [pfx1] using this
    have hvs_eq : pfx ++ pushTup res vs₀ = (pfx ++ pfx1) ++ vs₀ := by
      rw [pushTup_eq_append res vs₀, List.append_assoc]
    have hlv0 : argsLvlsLt vs₀.length argsL := argsLvlsLt_of_toLvl haL
    have hnd1 : NodeEvalOk m (pushTup res vs₀) ⟨vs₀.length, .letOp ⟨op.code, argsL⟩⟩ := by
      rw [pushTup_eq_append res vs₀]
      refine ⟨argsVal, res, ?_, hiff, fun t s hs => ?_⟩
      · rw [denoteArgsLvl_append_right pfx1 vs₀ hlv0, denoteArgs_toLvl vs₀ haL, hda]
      · exact lookupLvl_append_left pfx1 vs₀ t (by omega)
    have hnd_full : NodeEvalOk m (pfx ++ pushTup res vs₀)
        ⟨vs₀.length, .letOp ⟨op.code, argsL⟩⟩ := by
      refine nodeEvalOk_append m pfx (pushTup res vs₀)
        (by rw [hlen1]; dsimp [SchedNode.arity, SchedNode.outs]; omega) ?_ hnd1
      dsimp only []
      rw [hlen1]
      exact argsLvlsLt_mono (Nat.le_add_right _ _) hlv0
    refine ⟨pfx ++ pfx1, ?_, ?_, ?_⟩
    · rw [← hvs_eq]; exact htot
    · intro nd hmem
      rw [← hvs_eq]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnd_full
      · exact hrest nd hmem'
    · rw [← hvs_eq]; exact htail
  | count + 1, vs₀, .load t a k, nodes, totD, tail, hex, hwp => by
    dsimp only [extractWindow] at hex
    cases haL : argToLvl vs₀.length a <;> rw [haL] at hex
    · contradiction
    rename_i aL
    cases hrec : extractWindow count (vs₀.length + 1) k <;> rw [hrec] at hex
    · contradiction
    rename_i r
    rcases r with ⟨rest, totD', tail'⟩
    cases hex
    dsimp only [denote] at hwp
    cases hda : denoteArg vs₀ a <;> rw [hda] at hwp
    · exact False.elim hwp
    rename_i aVal
    dsimp only [wp] at hwp
    rcases hwp with ⟨v, hload, hk⟩
    have hlen1 : (⟨t, v⟩ :: vs₀).length = vs₀.length + 1 := rfl
    rw [← hlen1] at hrec
    obtain ⟨pfx, htot, hrest, htail⟩ :=
      extractWindow_peel count (⟨t, v⟩ :: vs₀) k rest totD tail hrec hk
    have hvs_eq : pfx ++ (⟨t, v⟩ :: vs₀) = (pfx ++ [⟨t, v⟩]) ++ vs₀ := by simp
    have hlv0 : argLvlsLt vs₀.length aL := argLvlsLt_of_toLvl haL
    have hnd1 : NodeEvalOk m ([⟨t, v⟩] ++ vs₀) ⟨vs₀.length, .loadOp t aL⟩ := by
      refine ⟨aVal, v, ?_, hload, fun u => ?_⟩
      · rw [denoteArgLvl_append_right [⟨t, v⟩] vs₀ hlv0, denoteArg_toLvl vs₀ haL, hda]
      · simpa using lookupLvl_append_left [⟨t, v⟩] vs₀ u (s := 0) (Nat.zero_lt_succ 0)
    have hnd_full : NodeEvalOk m (pfx ++ (⟨t, v⟩ :: vs₀)) ⟨vs₀.length, .loadOp t aL⟩ := by
      refine nodeEvalOk_append m pfx (⟨t, v⟩ :: vs₀) (Nat.le_refl _) ?_ hnd1
      cases aL with
      | imm _ => trivial
      | var l => exact Nat.lt_succ_of_lt hlv0
    refine ⟨pfx ++ [⟨t, v⟩], ?_, ?_, ?_⟩
    · rw [← hvs_eq]; exact htot
    · intro nd hmem
      rw [← hvs_eq]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnd_full
      · exact hrest nd hmem'
    · rw [← hvs_eq]; exact htail
  | _ + 1, _, .store _ _ _, _, _, _, hex, _ => nomatch hex
  | _ + 1, _, .call _ _ _ _, _, _, _, hex, _ => nomatch hex
  | _ + 1, _, .jnz _ _ _, _, _, _, hex, _ => nomatch hex
  | _ + 1, _, .jump _ _, _, _, _, hex, _ => nomatch hex
  | _ + 1, _, .ret _, _, _, _, hex, _ => nomatch hex
  | _ + 1, _, .exit _ _, _, _, _, hex, _ => nomatch hex
  | _ + 1, _, .hlt, _, _, _, hex, _ => nomatch hex
  | _ + 1, _, .group _ _, _, _, _, hex, _ => nomatch hex

private theorem listGet?_mem {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α}, listGet? xs i = some x → x ∈ xs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by injection h with h'; subst h'; exact List.mem_cons_self
  | _ :: rest, i + 1, _, h => List.mem_cons_of_mem _ (listGet?_mem h)

private theorem selectNodes_mem {nodes : List LvlNode} :
    ∀ {perm : List Nat} {pnds : List LvlNode},
    selectNodes nodes perm = some pnds → ∀ nd ∈ pnds, nd ∈ nodes
  | [], _, h, _, hm => by injection h with h'; subst h'; nomatch hm
  | i :: is, _, h, nd, hm => by
    dsimp only [selectNodes] at h
    cases hg : listGet? nodes i <;> rw [hg] at h; · contradiction
    cases hs : selectNodes nodes is <;> rw [hs] at h; · contradiction
    injection h with h'; subst h'
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact listGet?_mem hg
    · exact selectNodes_mem hs nd hm'

private theorem checkBijection_spec {totD : Nat} {fwdMap invMap : Trie Nat}
    (h : checkBijection totD fwdMap invMap = true) {l : Nat} (hl : l < totD) :
    ∃ l' < totD, fwdMap.find? l = some l' ∧ invMap.find? l' = some l := by
  dsimp only [checkBijection] at h
  rw [List.all_eq_true] at h
  have hm := h l (List.mem_range.mpr hl)
  cases hf : fwdMap.find? l <;> rw [hf] at hm
  · contradiction
  rename_i l'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  exact ⟨l', hm.1, rfl, hm.2⟩

private theorem checkBijection_inj {totD : Nat} {fwdMap invMap : Trie Nat}
    (h : checkBijection totD fwdMap invMap = true)
    {l₁ l₂ l' : Nat} (hl₁ : l₁ < totD) (hl₂ : l₂ < totD)
    (h₁ : fwdMap.find? l₁ = some l') (h₂ : fwdMap.find? l₂ = some l') :
    l₁ = l₂ := by
  obtain ⟨_, _, hf₁, hi₁⟩ := checkBijection_spec h hl₁
  obtain ⟨_, _, hf₂, hi₂⟩ := checkBijection_spec h hl₂
  rw [h₁] at hf₁; cases hf₁
  rw [h₂] at hf₂; cases hf₂
  rw [hi₁] at hi₂; cases hi₂; rfl

private theorem checkOuterId_spec {d₀ : Nat} {fwdMap : Trie Nat}
    (h : checkOuterId d₀ fwdMap = true) {l : Nat} (hl : l < d₀) :
    fwdMap.find? l = some l := by
  dsimp only [checkOuterId] at h
  rw [List.all_eq_true] at h
  simpa using h l (List.mem_range.mpr hl)

private theorem checkNodePlacement_spec {totD : Nat} {fwdMap : Trie Nat} {newD : Nat}
    {nd : LvlNode} (h : checkNodePlacement totD fwdMap newD nd = true) :
    newD + nd.node.arity ≤ totD ∧
      ∀ s < nd.node.arity, nd.origBase + s < totD ∧
        fwdMap.find? (nd.origBase + s) = some (newD + s) := by
  dsimp only [checkNodePlacement] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun s hs => ?_⟩
  have hm := h.2 s (List.mem_range.mpr hs)
  simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hm

/-- Level agreement invariant between completed original environment `vs` and partial/complete
rescheduled environment `vs'`. -/
private def LvlAgree (totD : Nat) (fwdMap : Trie Nat)
    (vs vs' : List ((t : Ty) × Val t)) : Prop :=
  ∀ (t : Ty) (origLvl newLvl : Nat),
    origLvl < totD → fwdMap.find? origLvl = some newLvl → newLvl < vs'.length →
    lookupLvl vs' t newLvl = lookupLvl vs t origLvl

private theorem lvlAgree_init {d₀ totD : Nat} {fwdMap invMap : Trie Nat}
    {pfx vs₀ : List ((t : Ty) × Val t)} (hd₀ : vs₀.length = d₀) (hle : d₀ ≤ totD)
    (hout : checkOuterId d₀ fwdMap = true)
    (hbij : checkBijection totD fwdMap invMap = true) :
    LvlAgree totD fwdMap (pfx ++ vs₀) vs₀ := by
  intro t origLvl newLvl horig hfind hnew
  rw [hd₀] at hnew
  have hself : fwdMap.find? newLvl = some newLvl := checkOuterId_spec hout hnew
  have heq : origLvl = newLvl :=
    checkBijection_inj hbij horig (Nat.lt_of_lt_of_le hnew hle) hfind hself
  subst heq
  rw [lookupLvl_append_right pfx vs₀ t (by omega)]

private theorem denoteArg_fromLvl {totD : Nat} {fwdMap : Trie Nat}
    {vs vs' : List ((t : Ty) × Val t)} (hagr : LvlAgree totD fwdMap vs vs')
    {t : Ty} {a a' : Arg K t} (h : argFromLvl totD fwdMap vs'.length a = some a') :
    denoteArg vs' a' = denoteArgLvl vs a := by
  cases a with
  | imm _ => dsimp only [argFromLvl] at h; cases h; rfl
  | var origLvl =>
    let ol : Nat := origLvl
    dsimp only [argFromLvl] at h
    by_cases horig : ol < totD
    · change (if ol < totD then
          match fwdMap.find? ol with
          | some nl => if nl < vs'.length then some (Arg.var (vs'.length - 1 - nl)) else none
          | none => none
        else none) = some a' at h
      simp only [horig, ↓reduceIte] at h
      cases hf : fwdMap.find? ol <;> rw [hf] at h
      · contradiction
      rename_i newLvl
      by_cases hnew : newLvl < vs'.length
      · simp only [hnew, ↓reduceIte] at h
        cases h
        have hlook : lookupV vs' t (vs'.length - 1 - newLvl) = lookupLvl vs t origLvl := by
          have h1 := hagr t ol newLvl horig hf hnew
          simp only [lookupLvl, hnew, ↓reduceIte] at h1
          exact h1
        dsimp only [denoteArg, denoteArgLvl]
        rw [hlook]
        cases lookupLvl vs t origLvl <;> rfl
      · simp only [hnew, ↓reduceIte] at h; contradiction
    · change (if ol < totD then _ else none) = some a' at h
      simp only [horig, ↓reduceIte] at h; contradiction

private theorem denoteArgs_fromLvl {totD : Nat} {fwdMap : Trie Nat}
    {vs vs' : List ((t : Ty) × Val t)} (hagr : LvlAgree totD fwdMap vs vs') :
    {ts : List Ty} → {as as' : Tup (Arg K) ts} →
    argsFromLvl totD fwdMap vs'.length as = some as' →
    denoteArgs vs' as' = denoteArgsLvl vs as
  | [], (), (), _ => rfl
  | _ :: _, (a, as), _, h => by
    dsimp only [argsFromLvl] at h
    cases ha : argFromLvl totD fwdMap vs'.length a <;> rw [ha] at h; · contradiction
    cases has : argsFromLvl totD fwdMap vs'.length as <;> rw [has] at h; · contradiction
    cases h
    dsimp only [denoteArgs, denoteArgsLvl]
    rw [denoteArg_fromLvl hagr ha, denoteArgs_fromLvl hagr has]
    cases denoteArgLvl vs a <;> cases denoteArgsLvl vs as <;> rfl

private theorem denoteArg_remapTail {totD : Nat} {fwdMap : Trie Nat}
    {vs vs' : List ((t : Ty) × Val t)}
    (hlen : vs.length = totD) (hlen' : vs'.length = totD)
    (hagr : LvlAgree totD fwdMap vs vs')
    (ext : List ((t : Ty) × Val t)) {t : Ty} {a a' : Arg K t}
    (h : remapTailArg totD fwdMap ext.length a = some a') :
    denoteArg (ext ++ vs') a' = denoteArg (ext ++ vs) a := by
  cases a with
  | imm _ => dsimp only [remapTailArg] at h; cases h; rfl
  | var idx =>
    let i : Nat := idx
    dsimp only [remapTailArg] at h
    by_cases hloc : i < ext.length
    · change (if i < ext.length then some (Arg.var i) else _) = some a' at h
      simp only [hloc, ↓reduceIte] at h; cases h
      have h1 := lookupV_append_left ext vs' t hloc
      have h2 := lookupV_append_left ext vs t hloc
      dsimp only [denoteArg]
      rw [show lookupV (ext ++ vs') t idx = lookupV (ext ++ vs) t idx from h1.trans h2.symm]
    · change (if i < ext.length then some (Arg.var i) else
        if i - ext.length < totD then
          match fwdMap.find? (totD - 1 - (i - ext.length)) with
          | some nl =>
            if nl < totD then some (Arg.var (ext.length + (totD - 1 - nl))) else none
          | none => none
        else none) = some a' at h
      simp only [hloc, ↓reduceIte] at h
      by_cases hrel : i - ext.length < totD
      · simp only [hrel, ↓reduceIte] at h
        cases hf : fwdMap.find? (totD - 1 - (i - ext.length)) <;> rw [hf] at h
        · contradiction
        rename_i newLvl
        by_cases hnew : newLvl < totD
        · simp only [hnew, ↓reduceIte] at h; cases h
          have horig : totD - 1 - (i - ext.length) < totD := by omega
          have hl := hagr t (totD - 1 - (i - ext.length)) newLvl horig hf
            (by rw [hlen']; exact hnew)
          simp only [lookupLvl, hlen, hlen', horig, hnew, ↓reduceIte] at hl
          have hinv : totD - 1 - (totD - 1 - (i - ext.length)) = i - ext.length := by omega
          rw [hinv] at hl
          have hidx_eq : i = ext.length + (i - ext.length) := by omega
          have heqV : lookupV (ext ++ vs') t (ext.length + (totD - 1 - newLvl)) =
              lookupV (ext ++ vs) t idx :=
            (lookupV_append_right ext vs' t (totD - 1 - newLvl)).trans
              (hl.trans ((lookupV_append_right ext vs t (i - ext.length)).symm.trans
                (congrArg (lookupV (ext ++ vs) t) hidx_eq.symm)))
          dsimp only [denoteArg]
          rw [heqV]
        · simp only [hnew, ↓reduceIte] at h; contradiction
      · simp only [hrel, ↓reduceIte] at h; contradiction

private theorem denoteArgs_remapTail {totD : Nat} {fwdMap : Trie Nat}
    {vs vs' : List ((t : Ty) × Val t)}
    (hlen : vs.length = totD) (hlen' : vs'.length = totD)
    (hagr : LvlAgree totD fwdMap vs vs')
    (ext : List ((t : Ty) × Val t)) :
    {ts : List Ty} → {as as' : Tup (Arg K) ts} →
    remapTailArgs totD fwdMap ext.length as = some as' →
    denoteArgs (ext ++ vs') as' = denoteArgs (ext ++ vs) as
  | [], (), (), _ => rfl
  | _ :: _, (a, as), _, h => by
    dsimp only [remapTailArgs] at h
    cases ha : remapTailArg totD fwdMap ext.length a <;> rw [ha] at h; · contradiction
    cases has : remapTailArgs totD fwdMap ext.length as <;> rw [has] at h; · contradiction
    cases h
    dsimp only [denoteArgs]
    rw [denoteArg_remapTail hlen hlen' hagr ext ha,
        denoteArgs_remapTail hlen hlen' hagr ext has]

mutual
private theorem denote_remapTail {rs : List Ty} {totD : Nat} {fwdMap : Trie Nat}
    {vs vs' : List ((t : Ty) × Val t)}
    (hlen : vs.length = totD) (hlen' : vs'.length = totD)
    (hagr : LvlAgree totD fwdMap vs vs') :
    (tf : TFlat rs) → (ext : List ((t : Ty) × Val t)) →
    (ls : List ((ts : List Ty) × Cont ts)) → {tf' : TFlat rs} →
    remapTail totD fwdMap ext.length tf = some tf' →
    denote Val Cont tf' (ext ++ vs') ls = denote Val Cont tf (ext ++ vs) ls
  | .let_ (ts := ts) op k, ext, ls, _, h => by
    dsimp only [remapTail] at h
    cases ha : remapTailArgs totD fwdMap ext.length op.args <;> rw [ha] at h; · contradiction
    cases hk : remapTail totD fwdMap (ext.length + ts.length) k <;> rw [hk] at h; · contradiction
    cases h
    dsimp only [denote]
    rw [denoteArgs_remapTail hlen hlen' hagr ext ha]
    cases denoteArgs (ext ++ vs) op.args with
    | none => rfl
    | some _ =>
      dsimp only
      congr 1; funext xs
      have hp1 : pushTup xs (ext ++ vs') = pushTup xs ext ++ vs' := by
        rw [pushTup_eq_append xs (ext ++ vs'), pushTup_eq_append xs ext, List.append_assoc]
      have hp2 : pushTup xs (ext ++ vs) = pushTup xs ext ++ vs := by
        rw [pushTup_eq_append xs (ext ++ vs), pushTup_eq_append xs ext, List.append_assoc]
      rw [hp1, hp2]
      have helen : (pushTup xs ext).length = ext.length + ts.length := pushTup_length xs ext
      rw [← helen] at hk
      exact denote_remapTail hlen hlen' hagr k (pushTup xs ext) ls hk
  | .load t a k, ext, ls, _, h => by
    dsimp only [remapTail] at h
    cases ha : remapTailArg totD fwdMap ext.length a <;> rw [ha] at h; · contradiction
    cases hk : remapTail totD fwdMap (ext.length + 1) k <;> rw [hk] at h; · contradiction
    cases h
    dsimp only [denote]
    rw [denoteArg_remapTail hlen hlen' hagr ext ha]
    cases denoteArg (ext ++ vs) a with
    | none => rfl
    | some _ =>
      dsimp only
      congr 1; funext v
      exact denote_remapTail hlen hlen' hagr k (⟨t, v⟩ :: ext) ls hk
  | .store v a k, ext, ls, _, h => by
    dsimp only [remapTail] at h
    cases hv : remapTailArg totD fwdMap ext.length v <;> rw [hv] at h; · contradiction
    cases ha : remapTailArg totD fwdMap ext.length a <;> rw [ha] at h; · contradiction
    cases hk : remapTail totD fwdMap ext.length k <;> rw [hk] at h; · contradiction
    cases h
    dsimp only [denote]
    rw [denoteArg_remapTail hlen hlen' hagr ext hv, denoteArg_remapTail hlen hlen' hagr ext ha]
    cases denoteArg (ext ++ vs) v with
    | none => rfl
    | some _ =>
      cases denoteArg (ext ++ vs) a with
      | none => rfl
      | some _ =>
        dsimp only
        congr 1; exact denote_remapTail hlen hlen' hagr k ext ls hk
  | .call f bs args k _, ext, ls, _, h => by
    dsimp only [remapTail] at h
    cases ha : remapTailArgs totD fwdMap ext.length args <;> rw [ha] at h; · contradiction
    cases hk : remapTail totD fwdMap (ext.length + bs.length) k <;> rw [hk] at h; · contradiction
    cases h
    dsimp only [denote]
    rw [denoteArgs_remapTail hlen hlen' hagr ext ha]
    cases denoteArgs (ext ++ vs) args with
    | none => rfl
    | some _ =>
      dsimp only
      congr 1; funext xs
      have hp1 : pushTup xs (ext ++ vs') = pushTup xs ext ++ vs' := by
        rw [pushTup_eq_append xs (ext ++ vs'), pushTup_eq_append xs ext, List.append_assoc]
      have hp2 : pushTup xs (ext ++ vs) = pushTup xs ext ++ vs := by
        rw [pushTup_eq_append xs (ext ++ vs), pushTup_eq_append xs ext, List.append_assoc]
      rw [hp1, hp2]
      have helen : (pushTup xs ext).length = ext.length + bs.length := pushTup_length xs ext
      rw [← helen] at hk
      exact denote_remapTail hlen hlen' hagr k (pushTup xs ext) ls hk
  | .jnz c t e, ext, ls, _, h => by
    dsimp only [remapTail] at h
    cases hc : remapTailArg totD fwdMap ext.length c <;> rw [hc] at h; · contradiction
    cases ht : remapTail totD fwdMap ext.length t <;> rw [ht] at h; · contradiction
    cases he : remapTail totD fwdMap ext.length e <;> rw [he] at h; · contradiction
    cases h
    dsimp only [denote]
    rw [denoteArg_remapTail hlen hlen' hagr ext hc]
    cases denoteArg (ext ++ vs) c with
    | none => rfl
    | some _ =>
      dsimp only
      rw [denote_remapTail hlen hlen' hagr t ext ls ht,
          denote_remapTail hlen hlen' hagr e ext ls he]
  | .jump j args, ext, ls, _, h => by
    dsimp only [remapTail] at h
    cases ha : remapTailArgs totD fwdMap ext.length args <;> rw [ha] at h; · contradiction
    injection h with e; subst e
    dsimp only [denote]; rw [denoteArgs_remapTail hlen hlen' hagr ext ha]
  | .ret vsR, ext, _, _, h => by
    dsimp only [remapTail] at h
    cases ha : remapTailArgs totD fwdMap ext.length vsR <;> rw [ha] at h; · contradiction
    injection h with e; subst e
    dsimp only [denote]; rw [denoteArgs_remapTail hlen hlen' hagr ext ha]
  | .exit f args, ext, _, _, h => by
    dsimp only [remapTail] at h
    cases ha : remapTailArgs totD fwdMap ext.length args <;> rw [ha] at h; · contradiction
    injection h with e; subst e
    dsimp only [denote]; rw [denoteArgs_remapTail hlen hlen' hagr ext ha]
  | .hlt, _, _, _, h => by
    dsimp only [remapTail] at h; injection h with e; subst e; rfl
  | .group bodies k, ext, ls, _, h => by
    dsimp only [remapTail] at h
    cases hb : remapTailB totD fwdMap ext.length bodies <;> rw [hb] at h; · contradiction
    cases hk : remapTail totD fwdMap ext.length k <;> rw [hk] at h; · contradiction
    injection h with e; subst e
    dsimp only [denote]
    congr 1
    · funext Js; exact denoteB_remapTail hlen hlen' hagr bodies ext (pushTup Js ls) hb
    · funext Js; exact denote_remapTail hlen hlen' hagr k ext (pushTup Js ls) hk
  | .roAddr .., _, _, _, h | .fnAddr .., _, _, _, h | .callTable .., _, _, _, h
  | .callInd .., _, _, _, h | .stackalloc .., _, _, _, h => by cases h

private theorem denoteB_remapTail {rs : List Ty} {totD : Nat} {fwdMap : Trie Nat}
    {vs vs' : List ((t : Ty) × Val t)}
    (hlen : vs.length = totD) (hlen' : vs'.length = totD)
    (hagr : LvlAgree totD fwdMap vs vs') :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → (ext : List ((t : Ty) × Val t)) →
    (ls : List ((ts : List Ty) × Cont ts)) → {tb' : TBlocks rs sig} →
    remapTailB totD fwdMap ext.length tb = some tb' →
    denoteB Val Cont tb' (ext ++ vs') ls = denoteB Val Cont tb (ext ++ vs) ls
  | _, .nil, _, _, _, h => by
    dsimp only [remapTailB] at h; injection h with e; subst e; rfl
  | _, .cons (ts := ts) b bs, ext, ls, _, h => by
    dsimp only [remapTailB] at h
    cases hb : remapTail totD fwdMap (ext.length + ts.length) b <;> rw [hb] at h; · contradiction
    cases hbs : remapTailB totD fwdMap ext.length bs <;> rw [hbs] at h; · contradiction
    injection h with e; subst e
    dsimp only [denoteB]
    congr 1
    · funext xs
      have hp1 : pushTup xs (ext ++ vs') = pushTup xs ext ++ vs' := by
        rw [pushTup_eq_append xs (ext ++ vs'), pushTup_eq_append xs ext, List.append_assoc]
      have hp2 : pushTup xs (ext ++ vs) = pushTup xs ext ++ vs := by
        rw [pushTup_eq_append xs (ext ++ vs), pushTup_eq_append xs ext, List.append_assoc]
      rw [hp1, hp2]
      have helen : (pushTup xs ext).length = ext.length + ts.length := pushTup_length xs ext
      rw [← helen] at hb
      exact denote_remapTail hlen hlen' hagr b (pushTup xs ext) ls hb
    · exact denoteB_remapTail hlen hlen' hagr bs ext ls hbs
end

private theorem lvlAgree_step {totD : Nat} {fwdMap invMap : Trie Nat}
    {vs vs' : List ((t : Ty) × Val t)} (hbij : checkBijection totD fwdMap invMap = true)
    (hagr : LvlAgree totD fwdMap vs vs')
    {origBase : Nat} {pfx1 : List ((t : Ty) × Val t)}
    (hplace : ∀ s < pfx1.length, origBase + s < totD ∧
      fwdMap.find? (origBase + s) = some (vs'.length + s))
    (hout : ∀ (t : Ty) (s : Nat), s < pfx1.length →
      lookupLvl vs t (origBase + s) = lookupLvl pfx1 t s) :
    LvlAgree totD fwdMap vs (pfx1 ++ vs') := by
  intro t origLvl newLvl horig hfind hnew
  rw [List.length_append] at hnew
  by_cases hlt : newLvl < vs'.length
  · rw [lookupLvl_append_right pfx1 vs' t hlt]
    exact hagr t origLvl newLvl horig hfind hlt
  · let s := newLvl - vs'.length
    have hs : s < pfx1.length := by omega
    have hnew_eq : newLvl = vs'.length + s := by omega
    rw [hnew_eq] at hfind ⊢
    obtain ⟨hob_lt, hfb⟩ := hplace s hs
    have heq : origLvl = origBase + s :=
      checkBijection_inj hbij horig hob_lt hfind hfb
    subst heq
    rw [lookupLvl_append_left pfx1 vs' t hs, hout t s hs]

private theorem emitPermNodes_sound {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {ls : List ((ts : List Ty) × Cont ts)}
    {totD : Nat} {fwdMap invMap : Trie Nat}
    {vs : List ((t : Ty) × Val t)} (hlen : vs.length = totD)
    (hbij : checkBijection totD fwdMap invMap = true)
    {tail tail' : TFlat rs} (htail_map : remapTail totD fwdMap 0 tail = some tail')
    (htail_wp : wp Γ Q X (denote Val Cont tail vs ls) m) :
    ∀ (pnds : List LvlNode) (vs' : List ((t : Ty) × Val t)) {tf' : TFlat rs},
    (∀ nd ∈ pnds, NodeEvalOk m vs nd) →
    LvlAgree totD fwdMap vs vs' →
    emitPermNodes totD fwdMap vs'.length pnds tail' = some tf' →
    wp Γ Q X (denote Val Cont tf' vs' ls) m
  | [], vs', _, _, hagr, hemit => by
    dsimp only [emitPermNodes] at hemit
    split at hemit <;> rename_i heq
    · injection hemit with e; subst e
      have hlen' : vs'.length = totD := beq_iff_eq.mp heq
      have hden := denote_remapTail hlen hlen' hagr tail [] ls htail_map
      simpa using hden ▸ htail_wp
    · contradiction
  | nd :: rest, vs', _, hnds, hagr, hemit => by
    dsimp only [emitPermNodes] at hemit
    cases hpl : checkNodePlacement totD fwdMap vs'.length nd <;> rw [hpl] at hemit
    · simp at hemit
    simp only [↓reduceIte] at hemit
    have ⟨_, hplace⟩ := checkNodePlacement_spec hpl
    have hok := hnds nd List.mem_cons_self
    have hrest_ok : ∀ n ∈ rest, NodeEvalOk m vs n := fun n hm => hnds n (List.mem_cons_of_mem _ hm)
    rcases nd with ⟨ob, node⟩
    cases node with
    | @letOp ts op =>
      dsimp only [] at hemit
      cases ha' : argsFromLvl totD fwdMap vs'.length op.args <;> rw [ha'] at hemit
      · contradiction
      rename_i args'
      cases hk' : emitPermNodes totD fwdMap (vs'.length + ts.length) rest tail' <;>
        rw [hk'] at hemit
      · contradiction
      cases hemit
      dsimp only [NodeEvalOk] at hok
      rcases hok with ⟨argsVal, res, hda_vs, hiff, houts⟩
      have hda' : denoteArgs vs' args' = some argsVal := by
        rw [denoteArgs_fromLvl hagr ha', hda_vs]
      dsimp only [denote]; rw [hda']
      dsimp only [wp, Op.wp]
      refine (hiff _).mpr ?_
      let pfx1 := pushTup res []
      have hpfx1_len : pfx1.length = ts.length := by
        have := pushTup_length res ([] : List ((t : Ty) × Val t)); simpa [pfx1] using this
      have hagr' : LvlAgree totD fwdMap vs (pushTup res vs') := by
        rw [pushTup_eq_append res vs']
        dsimp only [SchedNode.arity, SchedNode.outs] at hplace
        exact lvlAgree_step hbij hagr
          (fun s hs => hplace s (hpfx1_len ▸ hs))
          (fun t s hs => houts t s (hpfx1_len ▸ hs))
      have hlen_next : (pushTup res vs').length = vs'.length + ts.length := pushTup_length res vs'
      rw [← hlen_next] at hk'
      exact emitPermNodes_sound hlen hbij htail_map htail_wp rest (pushTup res vs') hrest_ok
        hagr' hk'
    | loadOp t a =>
      dsimp only [] at hemit
      cases ha' : argFromLvl totD fwdMap vs'.length a <;> rw [ha'] at hemit
      · contradiction
      rename_i a'
      cases hk' : emitPermNodes totD fwdMap (vs'.length + 1) rest tail' <;> rw [hk'] at hemit
      · contradiction
      cases hemit
      dsimp only [NodeEvalOk] at hok
      rcases hok with ⟨aVal, v, hda_vs, hload, hout⟩
      have hda' : denoteArg vs' a' = some aVal := by
        rw [denoteArg_fromLvl hagr ha', hda_vs]
      dsimp only [denote]; rw [hda']
      dsimp only [wp]
      refine ⟨v, hload, ?_⟩
      have hagr' : LvlAgree totD fwdMap vs ([⟨t, v⟩] ++ vs') :=
        lvlAgree_step hbij hagr
          (fun s hs => by
            have hs0 : s = 0 := by simpa using hs
            subst hs0; exact hplace 0 (Nat.zero_lt_succ 0))
          (fun u s hs => by
            have hs0 : s = 0 := by simpa using hs
            subst hs0; simpa using hout u)
      have hlen_next : (⟨t, v⟩ :: vs').length = vs'.length + 1 := rfl
      rw [← hlen_next] at hk'
      exact emitPermNodes_sound hlen hbij htail_map htail_wp rest (⟨t, v⟩ :: vs') hrest_ok
        hagr' hk'

private theorem rewriteWindow_sound {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {vs₀ : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {perm : List Nat} {tf tf' : TFlat rs}
    (hrw : rewriteWindow? vs₀.length perm tf = some tf')
    (hwp : wp Γ Q X (denote Val Cont tf vs₀ ls) m) :
    wp Γ Q X (denote Val Cont tf' vs₀ ls) m := by
  dsimp only [rewriteWindow?] at hrw
  cases hex : extractWindow perm.length vs₀.length tf <;> rw [hex] at hrw
  · contradiction
  rename_i r
  rcases r with ⟨nodes, totD, tail⟩
  dsimp only [] at hrw
  split at hrw <;> rename_i hperm_chk
  · cases hsel : selectNodes nodes perm <;> rw [hsel] at hrw
    · contradiction
    rename_i permNodes
    dsimp only [] at hrw
    split at hrw <;> rename_i hmaps_chk
    · cases htm : remapTail totD (buildLevelMaps vs₀.length permNodes).1 0 tail <;>
        rw [htm] at hrw
      · contradiction
      rename_i tail'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm_chk hmaps_chk
      obtain ⟨pfx, htot, hnodes_ok, htail_wp⟩ :=
        extractWindow_peel perm.length vs₀ tf nodes totD tail hex hwp
      have hpnds_ok : ∀ nd ∈ permNodes, NodeEvalOk m (pfx ++ vs₀) nd :=
        fun nd hm => hnodes_ok nd (selectNodes_mem hsel nd hm)
      have hagr₀ : LvlAgree totD (buildLevelMaps vs₀.length permNodes).1 (pfx ++ vs₀) vs₀ :=
        lvlAgree_init rfl hperm_chk.2 hmaps_chk.1 hmaps_chk.2
      exact emitPermNodes_sound htot hmaps_chk.2 htm htail_wp permNodes vs₀ hpnds_ok hagr₀ hrw
    · contradiction
  · contradiction

private theorem rewriteSchedPermAt_sound {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (skip : Nat) (perm : List Nat) (vs₀ : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × Cont ts)) {m : Mem 64} {tf tf' : TFlat rs}
    (hrw : rewriteSchedPermAt? vs₀.length skip perm tf = some tf')
    (hwp : wp Γ Q X (denote Val Cont tf vs₀ ls) m) :
    wp Γ Q X (denote Val Cont tf' vs₀ ls) m := by
  induction skip generalizing vs₀ m tf tf' with
  | zero => exact rewriteWindow_sound hrw hwp
  | succ skip ih =>
    cases tf with
    | @let_ ts op k =>
      dsimp only [rewriteSchedPermAt?] at hrw
      cases hk : rewriteSchedPermAt? (vs₀.length + ts.length) skip perm k <;> rw [hk] at hrw
      · contradiction
      cases hrw
      dsimp only [denote] at hwp ⊢
      cases hda : denoteArgs vs₀ op.args <;> rw [hda] at hwp
      · exact False.elim hwp
      dsimp only [wp] at hwp ⊢
      refine Op.wp_mono (fun xs hxs => ?_) hwp
      have hlen : (pushTup xs vs₀).length = vs₀.length + ts.length := pushTup_length xs vs₀
      rw [← hlen] at hk
      exact ih (pushTup xs vs₀) hk hxs
    | load t a k =>
      dsimp only [rewriteSchedPermAt?] at hrw
      cases hk : rewriteSchedPermAt? (vs₀.length + 1) skip perm k <;> rw [hk] at hrw
      · contradiction
      cases hrw
      dsimp only [denote] at hwp ⊢
      cases hda : denoteArg vs₀ a <;> rw [hda] at hwp
      · exact False.elim hwp
      rcases hwp with ⟨v, hv, hk_wp⟩
      exact ⟨v, hv, ih (⟨t, v⟩ :: vs₀) hk hk_wp⟩
    | store v a k =>
      dsimp only [rewriteSchedPermAt?] at hrw
      cases hk : rewriteSchedPermAt? vs₀.length skip perm k <;> rw [hk] at hrw
      · contradiction
      cases hrw
      dsimp only [denote] at hwp ⊢
      cases hv : denoteArg vs₀ v <;> rw [hv] at hwp
      · exact False.elim hwp
      cases ha : denoteArg vs₀ a <;> rw [ha] at hwp
      · exact False.elim hwp
      exact ⟨hwp.1, ih vs₀ hk hwp.2⟩
    | _ => nomatch hrw

/-- Core `TFlat` schedule-permutation soundness (`<= std3`): for any untrusted `[H1]` `SchedPerm`
certificate passing `checkSchedPerm` (or unconditionally via fallback), `applySchedPerm` preserves
`wp` over `denoteFunc`. -/
theorem applySchedPerm_sound {Γ : Env} {as rs : List Ty} (sh : SchedPerm) (tf : TFlat rs)
    (_hchk : checkSchedPerm as sh tf = true)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (hwp : Func.wp Γ (denoteFunc tf) xs m Q X) :
    Func.wp Γ (denoteFunc (applySchedPerm as sh tf)) xs m Q X := by
  dsimp only [Func.wp, denoteFunc, applySchedPerm] at hwp ⊢
  cases hrw : rewriteSchedPermAt? as.length sh.skip sh.perm tf
  · dsimp only; exact hwp
  · rename_i tf'
    dsimp only
    by_cases hwf : tf'.wfCheck (pushTypes as []) [] = true
    · simp only [hwf, ↓reduceIte]
      have hlen : (pushTup xs ([] : List ((t : Ty) × Val t))).length = as.length := by
        simpa using pushTup_length xs ([] : List ((t : Ty) × Val t))
      rw [← hlen] at hrw
      exact rewriteSchedPermAt_sound sh.skip sh.perm (pushTup xs []) [] hrw hwp
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte]; exact hwp

/-- Scope/type well-formedness (`TFlat.wfCheck`) of `applySchedPerm` whenever `checkSchedPerm`
returns `true`. -/
theorem applySchedPerm_wfCheck {as rs : List Ty} (sh : SchedPerm) (tf : TFlat rs)
    (hchk : checkSchedPerm as sh tf = true) :
    (applySchedPerm as sh tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [checkSchedPerm, applySchedPerm] at hchk ⊢
  cases hrw : rewriteSchedPermAt? as.length sh.skip sh.perm tf <;> rw [hrw] at hchk
  · contradiction
  · simp [hchk]

/-- Well-formedness (`Func.Wf`) of `applySchedPermFunc sh f` holds unconditionally (`<= std3`). -/
theorem applySchedPermFunc_wf {as rs : List Ty} (sh : SchedPerm) (f : Func as rs) :
    (applySchedPermFunc sh f).Wf :=
  Func.wf_of_denote (applySchedPerm as sh (reifyFunc f)) rfl

/-- End-to-end PHOAS `Func.spec` transfer (`<= std3`): rescheduling any `Func.Wf` function `f`
with a validated `SchedPerm` preserves its specification. -/
theorem applySchedPermFunc_sound {Γ : Env} {as rs : List Ty} (sh : SchedPerm) (f : Func as rs)
    (hwf : f.Wf) (hchk : checkSchedPerm as sh (reifyFunc f) = true)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (hspec : Func.spec Γ f xs m Q X) :
    Func.spec Γ (applySchedPermFunc sh f) xs m Q X :=
  applySchedPerm_sound sh (reifyFunc f) hchk xs m Q X (Func.renorm_spec hwf hspec)

/-- Multi-window `SchedPlan` soundness (`<= std3`). -/
theorem applySchedPlan_sound {Γ : Env} {as rs : List Ty} :
    ∀ (plan : SchedPlan) (tf : TFlat rs),
    checkSchedPlan as plan tf = true →
    ∀ (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost),
    Func.wp Γ (denoteFunc tf) xs m Q X →
    Func.wp Γ (denoteFunc (applySchedPlan as plan tf)) xs m Q X
  | [], _, _, _, _, _, _, hwp => hwp
  | sh :: rest, tf, hchk, xs, m, Q, X, hwp => by
    dsimp only [checkSchedPlan] at hchk
    simp only [Bool.and_eq_true] at hchk
    dsimp only [applySchedPlan, List.foldl]
    exact applySchedPlan_sound rest (applySchedPerm as sh tf) hchk.2 xs m Q X
      (applySchedPerm_sound sh tf hchk.1 xs m Q X hwp)

/-- Single-function `ModuleOk` transfer for a rescheduled PHOAS `Fn` (`<= std3`), directly
consumable by `linked_seg_cert!` and `qbe_realize`. -/
theorem applySchedPerm_single_moduleOk {Γ : Env} (sh : SchedPerm) (fn : Fn)
    (hwf : fn.Wf)
    (hchk : checkSchedPerm fn.as sh (reifyFunc fn.body) = true)
    (hacyc : ({ fns := [applySchedPermPhoasFn sh fn], externs := [], exits := [] } :
      Module).checkAcyclic = true)
    (hcorr : ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.spec Γ fn.body xs m Q X) :
    ModuleOk Γ ⟨[applySchedPermPhoasFn sh fn], [], [], []⟩ :=
  Module.moduleOk_of_checkAcyclic hacyc
    (fun f hf => by
      simp only [List.mem_singleton] at hf; subst hf
      exact applySchedPermFunc_wf sh fn.body)
    (fun f hf xs m Q X hspec => by
      simp only [List.mem_singleton] at hf; subst hf
      exact applySchedPermFunc_sound sh fn.body hwf hchk xs m Q X (hcorr xs m Q X hspec))

end

end LeanQbe.T.Examples.FiatCrypto.CryptOpt
