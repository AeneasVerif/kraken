module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.Gvn

/-!
# Loop-Invariant Code Motion (`Func.licm`)

Two-phase PHOAS loop-invariant code motion pass following the `TFlat` guess-and-check pattern:

1. **Untrusted `TFlat` analyzer (`buildHoistPlan`):**
   - Reifies `f` once via `reifyFunc f : TFlat rs` (`O(N)`, avoiding PHOAS closure re-traversal).
   - Identifies single-block and multi-block `.group` loops via local label cycle detection
     (`computeLoopMask`) and computes backedge-reachability (`buildReach` / `extReachMask`) so
     loop-exit-only cold branches (e.g. error/conflict exits) are not speculatively hoisted into
     loop-live registers.
   - Scans looping blocks top-down (`scanTFlat` / `scanLoopBlocks`) to extract transitively
     loop-invariant pure total `.let_` bindings (`OpCode.isLicmPure`) at the outermost loop
     `.group` to which they are invariant, deduplicating identical hoisted expressions via
     `PlanTbl` (`GvnTbl (fun _ => Unit)`).
2. **Verified PHOAS rewriter (`emitHoists`, `licmSweep`, `licmSweepB`):**
   - Locally validates `h.code.isLicmPure`, table non-duplication, and lexical availability of
     all operands in `env : VEnv V` (`Trie ((t : Ty) × V t)`) before emitting each hoisted
     `.let_` directly before `.group` (binding hoisted values lexically across `bodies` and `k`
     with zero block-parameter plumbing).
   - Replaces matching in-loop `.let_` nodes via `GvnTbl V` lookups.
   - No-op fast path: returns `f` unchanged when `plan.hasHoists = false`.

Correctness (`LeanQbe/T/LicmLemmas.lean`): `OpCode.isLicmPure_spec`, `licmSweep_wf`,
`licmSweep_wp`, `Func.licm_wf`, `Func.licm_spec`, `Func.licm_supportsSource`, `Fn.licm_wf`,
`Fn.licm_spec`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

public section

namespace LeanQbe.T

/-! ## Pure total deterministic opcode predicate -/

/-- True iff `code` is pure, total (never UB), and deterministic (no floating-point NaN
nondeterminism, no partial division/remainder UB, and no `mkpair`/`unpair` legality bridges), so
hoisting it before a `.group` is unconditionally sound in `wp` and preserves `supportsSource`. -/
@[expose] def OpCode.isLicmPure {as rs : List Ty} (code : OpCode as rs) : Bool :=
  let nf (t : Ty) : Bool := !t.hasFloat
  let nf2 (t u : Ty) : Bool := !t.hasFloat && !u.hasFloat
  let shuf (t : Ty) : Bool := !t.hasFloat && t.size != 0 && t.size % 128 == 0
  let t1 {α : Type} : α → Bool := fun _ => true
  let f1 {α : Type} : α → Bool := fun _ => false
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    nf nf nf nf nf nf nf nf nf (fun t _ => nf t)
    nf nf nf nf nf t1 t1 (fun t => t.bswapOk) t1 t1 t1 t1 t1
    (fun _ t _ _ => nf t) nf (fun t _ _ => nf t)
    Nat.ble Nat.ble (fun m n => Nat.ble n m) t1 t1 t1 t1 t1
    f1 f1 f1 f1 t1 t1 t1 t1 f2 f2
    (fun t u _ => nf2 t u)
    (fun t _ => shuf t) shuf (fun t _ => shuf t) (fun t _ => shuf t)
    true true true
    (fun _ t => nf t) nf nf2 (fun v e _ => nf2 v e) (fun v e _ => nf2 v e)
    (fun t _ => nf t) nf2
    f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false)
    f2 f2 f2 f2 f2 f2 f1 f1

/-! ## Hoist plan structures -/

/-- A single pure-total operation descriptor to hoist before a loop `.group`. Operands reference
lexical value-number levels (`Arg K`) already bound before `.group` or by earlier hoisted ops. -/
structure HoistOp : Type where
  sig : List Ty
  ts : List Ty
  code : OpCode sig ts
  args : Tup (Arg K) sig

mutual
/-- Structural hoist plan mirroring `Expr`, attaching `List HoistOp` to each `.group`. -/
inductive HoistPlan : Type
  | leaf : HoistPlan
  | node1 (k : HoistPlan) : HoistPlan
  | node2 (t e : HoistPlan) : HoistPlan
  | groupNode (hoists : List HoistOp) (bs : HoistBlocks) (k : HoistPlan) : HoistPlan

/-- Block-list companion of `HoistPlan`. -/
inductive HoistBlocks : Type
  | nil : HoistBlocks
  | cons (hd : HoistPlan) (tl : HoistBlocks) : HoistBlocks
end

@[expose] def HoistPlan.child1 (p : HoistPlan) : HoistPlan :=
  HoistPlan.casesOn (motive_1 := fun _ => HoistPlan) p
    .leaf (fun k => k) (fun _ _ => .leaf) (fun _ _ _ => .leaf)

@[expose] def HoistPlan.child2 (p : HoistPlan) : HoistPlan × HoistPlan :=
  HoistPlan.casesOn (motive_1 := fun _ => HoistPlan × HoistPlan) p
    (.leaf, .leaf) (fun _ => (.leaf, .leaf)) (fun pt pe => (pt, pe))
    (fun _ _ _ => (.leaf, .leaf))

@[expose] def HoistPlan.groupParts (p : HoistPlan) : List HoistOp × HoistBlocks × HoistPlan :=
  let dflt : List HoistOp × HoistBlocks × HoistPlan := ([], .nil, .leaf)
  HoistPlan.casesOn (motive_1 := fun _ => List HoistOp × HoistBlocks × HoistPlan) p
    dflt (fun _ => dflt) (fun _ _ => dflt) (fun hs bsP kP => (hs, bsP, kP))

@[expose] def HoistBlocks.uncons (bs : HoistBlocks) : HoistPlan × HoistBlocks :=
  HoistBlocks.casesOn (motive_2 := fun _ => HoistPlan × HoistBlocks) bs
    (.leaf, .nil) (fun ph pt => (ph, pt))

mutual
/-- True iff any `.group` in the plan schedules at least one hoisted operation. -/
@[expose] def HoistPlan.hasHoists (p : HoistPlan) : Bool :=
  HoistPlan.casesOn (motive_1 := fun _ => Bool) p
    false (fun k => k.hasHoists) (fun t e => t.hasHoists || e.hasHoists)
    (fun hs bs k => !hs.isEmpty || bs.hasHoists || k.hasHoists)
termination_by structural p

/-- Block-list companion of `HoistPlan.hasHoists`. -/
@[expose] def HoistBlocks.hasHoists (bs : HoistBlocks) : Bool :=
  HoistBlocks.casesOn (motive_2 := fun _ => Bool) bs
    false (fun h t => h.hasHoists || t.hasHoists)
termination_by structural bs
end

/-! ## Phase 1 (untrusted): `TFlat` loop detection, reachability, and hoist planning -/

namespace Licm

/-- Insert `x` into `xs` if not already present. -/
@[expose] def addUnique (x : Nat) (xs : List Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

mutual
/-- Collect deduplicated local jump targets in `[shift, shift + m)`, shifted back to `[0, m)`. -/
@[expose] def collectLocalJumps (shift m : Nat) {rs : List Ty}
    (tf : TFlat rs) (acc : List Nat) : List Nat :=
  TFlat.casesOn (motive_1 := fun _ => List Nat) tf
    (fun {_} _ k => collectLocalJumps shift m k acc)
    (fun _ k => collectLocalJumps shift m k acc)
    (fun _ k => collectLocalJumps shift m k acc)
    (fun _ _ k => collectLocalJumps shift m k acc)
    (fun {_} _ _ k => collectLocalJumps shift m k acc)
    (fun _ {_} _ _ k _ => collectLocalJumps shift m k acc)
    (fun _ {_} _ _ _ k => collectLocalJumps shift m k acc)
    (fun _ {_} _ _ k => collectLocalJumps shift m k acc)
    (fun _ _ _ _ k => collectLocalJumps shift m k acc)
    (fun _ t e => collectLocalJumps shift m e (collectLocalJumps shift m t acc))
    (fun {_} j _ => if shift ≤ j && j < shift + m then addUnique (j - shift) acc else acc)
    (fun _ => acc)
    (fun _ {_} _ => acc)
    acc
    (fun {sig} bodies k =>
      collectLocalJumps (shift + sig.length) m k
        (collectLocalJumpsB (shift + sig.length) m bodies acc))
termination_by structural tf

/-- Block-list companion of `collectLocalJumps`. -/
@[expose] def collectLocalJumpsB (shift m : Nat) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) (acc : List Nat) : List Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => List Nat) tb acc
    (fun {_} {_} b bs => collectLocalJumpsB shift m bs (collectLocalJumps shift m b acc))
termination_by structural tb
end

/-- Build local jump adjacency `(blockLabelIdx, succLabelIdxs)` for `TBlocks` of length `m`. -/
@[expose] def buildBlockAdj (m : Nat) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) : List (Nat × List Nat) :=
  TBlocks.casesOn (motive_2 := fun _ _ => List (Nat × List Nat)) tb []
    (fun {_} {sig'} b bs => (sig'.length, collectLocalJumps 0 m b []) :: buildBlockAdj m bs)
termination_by structural tb

/-- Return all local block label indices in `bodies` that lie on a cycle (self-loop or
multi-block cycle). Empty iff the `.group` is acyclic (not a loop). -/
@[expose]
def computeLoopMask {rs : List Ty} {sig : List (List Ty)} (bodies : TBlocks rs sig) : List Nat :=
  let m := sig.length
  let adj := buildBlockAdj m bodies
  adj.foldl (fun acc (lbl, succs) =>
    if (reachFixpoint forwardReachStep adj m succs).contains lbl then lbl :: acc else acc) []

mutual
/-- True iff every `.jump j` at group label depth `d` satisfies `p d j`. -/
@[expose] def allJumps (p : Nat → Nat → Bool) (d : Nat) {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k => allJumps p d k
  | .roAddr _ k => allJumps p d k
  | .fnAddr _ k => allJumps p d k
  | .load _ _ k => allJumps p d k
  | .store _ _ k => allJumps p d k
  | .call _ _ _ k _ => allJumps p d k
  | .callTable _ _ _ _ k => allJumps p d k
  | .callInd _ _ _ k => allJumps p d k
  | .stackalloc _ _ _ _ k => allJumps p d k
  | .jnz _ t e => allJumps p d t && allJumps p d e
  | .jump j _ => p d j
  | .ret _ => true
  | .exit _ _ => true
  | .hlt => true
  | .group (sig := sig) bodies k =>
    allJumpsB p (d + sig.length) bodies && allJumps p (d + sig.length) k

/-- Block-list companion of `allJumps`. -/
@[expose] def allJumpsB (p : Nat → Nat → Bool) (d : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => allJumps p d b && allJumpsB p d bs
end

/-- True iff `tf` contains any `.jump` targeting a label in `mask` (shifted by `shift`). -/
@[expose] def hasJumpInMask (mask : List Nat) (shift : Nat) {rs : List Ty} (tf : TFlat rs) : Bool :=
  !allJumps (fun d j => !(shift + d ≤ j && mask.contains (j - (shift + d)))) 0 tf

/-- Block-list companion of `hasJumpInMask`. -/
@[expose] def hasJumpInMaskB (mask : List Nat) (shift : Nat) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool :=
  !allJumpsB (fun d j => !(shift + d ≤ j && mask.contains (j - (shift + d)))) 0 tb

/-- Collect local block label indices in `bodies` that directly jump to `outerMask`. -/
@[expose] def directOuterReach (outerMask : List Nat) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) : List Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => List Nat) tb []
    (fun {_} {sig'} b bs =>
      let rest := directOuterReach outerMask bs
      if hasJumpInMask outerMask 0 b then sig'.length :: rest else rest)
termination_by structural tb

/-- Compute local block label indices in `bodies` that can reach `outerMask` in `≥ 1` steps. -/
@[expose] def extReachMask (outerMask : List Nat) {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) : List Nat :=
  if outerMask.isEmpty then []
  else
    let init := directOuterReach outerMask bodies
    if init.isEmpty then []
    else reachFixpoint backReachStep (buildBlockAdj sig.length bodies) sig.length init

mutual
/-- Mirror tree annotating each subexpression with whether it can reach a loop backedge. -/
inductive ReachTree : Type
  | leaf (reaches : Bool)
  | node1 (reaches : Bool) (k : ReachTree)
  | node2 (reaches : Bool) (t e : ReachTree)
  | groupNode (reaches : Bool) (bs : ReachBlocks) (k : ReachTree)

/-- Block-list companion of `ReachTree`. -/
inductive ReachBlocks : Type
  | nil
  | cons (hd : ReachTree) (tl : ReachBlocks)
end

/-- Decompose a `ReachTree` node for straight-line constructors. -/
@[expose] def roRtStep1 (rt : ReachTree) : Bool × ReachTree :=
  let dflt : Bool × ReachTree := (false, .leaf false)
  ReachTree.casesOn (motive_1 := fun _ => Bool × ReachTree) rt
    (fun _ => dflt) (fun r rk => (r, rk)) (fun _ _ _ => dflt) (fun _ _ _ => dflt)

/-- Record outer variable indices (`idx ≥ depth`, normalized by `idx - depth`) in `s`. -/
@[expose] def addOuterArg (depth : Nat) {t : Ty} (a : Arg K t) (s : Trie Unit) : Trie Unit :=
  Arg.casesOn a (fun idx => if depth ≤ idx then s.insert (idx - depth) () else s) (fun _ => s)

/-- Tuple companion of `addOuterArg`. -/
@[expose] def addOuterArgs (depth : Nat) {ts : List Ty}
    (xs : Tup (Arg K) ts) (s : Trie Unit) : Trie Unit :=
  List.casesOn (motive := fun u => Tup (Arg K) u → Trie Unit) ts (fun _ => s)
    (fun _ _ xs => addOuterArgs depth xs.2 (addOuterArg depth xs.1 s)) xs
termination_by structural ts

mutual
/-- Collect distinct outer variable indices referenced inside `tf` relative to binder `depth`. -/
@[expose] def collectOuter (depth : Nat) {rs : List Ty}
    (tf : TFlat rs) (s : Trie Unit) : Trie Unit :=
  TFlat.casesOn (motive_1 := fun _ => Trie Unit) tf
    (fun {ts} op k => collectOuter (depth + ts.length) k (addOuterArgs depth op.args s))
    (fun _ k => collectOuter (depth + 1) k s)
    (fun _ k => collectOuter (depth + 1) k s)
    (fun _ a k => collectOuter (depth + 1) k (addOuterArg depth a s))
    (fun {_} v a k => collectOuter depth k (addOuterArg depth v (addOuterArg depth a s)))
    (fun _ {_} bs args k _ => collectOuter (depth + bs.length) k (addOuterArgs depth args s))
    (fun _ {_} bs idx args k =>
      collectOuter (depth + bs.length) k (addOuterArg depth idx (addOuterArgs depth args s)))
    (fun fn {_} bs args k =>
      collectOuter (depth + bs.length) k (addOuterArg depth fn (addOuterArgs depth args s)))
    (fun _ _ ts body k => collectOuter (depth + ts.length) k (collectOuter (depth + 1) body s))
    (fun c t e => collectOuter depth e (collectOuter depth t (addOuterArg depth c s)))
    (fun {_} _ args => addOuterArgs depth args s)
    (fun vs => addOuterArgs depth vs s)
    (fun _ {_} args => addOuterArgs depth args s)
    s
    (fun {_} bodies k => collectOuter depth k (collectOuterB depth bodies s))
termination_by structural tf

/-- Block-list companion of `collectOuter`. -/
@[expose] def collectOuterB (depth : Nat) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) (s : Trie Unit) : Trie Unit :=
  TBlocks.casesOn (motive_2 := fun _ _ => Trie Unit) tb s
    (fun {ts} {_} b bs => collectOuterB depth bs (collectOuter (depth + ts.length) b s))
termination_by structural tb
end

/-- Count occupied entries in a `Trie Unit`. -/
@[expose] def trieCard (t : Trie Unit) : Nat :=
  Trie.casesOn t 0 fun v l r => trieCard l + (if v.isSome then 1 else 0) + trieCard r
termination_by structural t

/-- True for cheap ops (comparisons) that should not be hoisted out of cold branches (`jnzD ≥ 2`)
inside high-pressure loops (`> 8` outer live-in variables), since hoisting destroys flag fusion and
adds a live boolean spill slot. -/
@[expose] def isColdSkipOp {as rs : List Ty} (code : OpCode as rs) : Bool :=
  let f1 {α : Type} : α → Bool := fun _ => false
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  let f3 {α β γ : Type} : α → β → γ → Bool := fun _ _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f2 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1
    (fun _ _ _ _ => true) f1 (fun _ _ _ => false)
    f2 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1
    f2 f2 (fun _ _ _ => false) f2 f1 f2 f2 false false false
    f2 f1 f2 f3 f3 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1
    (fun _ _ _ _ => false) f2 f2 f2 f2 f2 f2 f1 f1

mutual
/-- Compute bottom-up backedge-reachability tree for `tf` against target label mask `mask`,
suppressing `.let_` hoist flags on cold-branch comparisons (`jnzD ≥ 2`) when `highPress` holds. -/
@[expose] def buildReachWith (highPress : Bool) (jnzD : Nat) (mask : List Nat) {rs : List Ty}
    (tf : TFlat rs) : Bool × ReachTree :=
  let step1 (r : Bool × ReachTree) : Bool × ReachTree := (r.1, .node1 r.1 r.2)
  let leaf : Bool × ReachTree := (false, .leaf false)
  TFlat.casesOn (motive_1 := fun _ => Bool × ReachTree) tf
    (fun {_} op k =>
      let rk := buildReachWith highPress jnzD mask k
      let skip := highPress && Nat.ble 2 jnzD && isColdSkipOp op.code
      (rk.1, .node1 (rk.1 && !skip) rk.2))
    (fun _ k => step1 (buildReachWith highPress jnzD mask k))
    (fun _ k => step1 (buildReachWith highPress jnzD mask k))
    (fun _ _ k => step1 (buildReachWith highPress jnzD mask k))
    (fun {_} _ _ k => step1 (buildReachWith highPress jnzD mask k))
    (fun _ {_} _ _ k _ => step1 (buildReachWith highPress jnzD mask k))
    (fun _ {_} _ _ _ k => step1 (buildReachWith highPress jnzD mask k))
    (fun _ {_} _ _ k => step1 (buildReachWith highPress jnzD mask k))
    (fun _ _ _ _ k => step1 (buildReachWith highPress jnzD mask k))
    (fun _ t e =>
      let rt := buildReachWith highPress (jnzD + 1) mask t
      let re := buildReachWith highPress (jnzD + 1) mask e
      let r := rt.1 || re.1
      (r, .node2 r rt.2 re.2))
    (fun {_} j _ =>
      let r := mask.contains j
      (r, .leaf r))
    (fun _ => leaf)
    (fun _ {_} _ => leaf)
    leaf
    (fun {sig} bodies k =>
      let outerMask := mask.map (· + sig.length)
      let ext := extReachMask outerMask bodies
      let mask' := ext ++ outerMask
      let rbs := buildReachWithB highPress jnzD mask' bodies
      let rk := buildReachWith highPress jnzD mask' k
      let r := rbs.1 || rk.1
      (r, .groupNode r rbs.2 rk.2))
termination_by structural tf

/-- Block-list companion of `buildReachWith`. -/
@[expose] def buildReachWithB (highPress : Bool) (jnzD : Nat) (mask : List Nat) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool × ReachBlocks :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool × ReachBlocks) tb (false, .nil)
    (fun {_} {_} b bs =>
      let rb := buildReachWith highPress jnzD mask b
      let rbs := buildReachWithB highPress jnzD mask bs
      (rb.1 || rbs.1, .cons rb.2 rbs.2))
termination_by structural tb
end

/-- Enable the cold-branch pressure gate when `bodies` references `> 8` outer live-in vars. -/
@[expose] def buildReachB (mask : List Nat) {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) : Bool × ReachBlocks :=
  let highPress := Nat.blt 8 (trieCard (collectOuterB 0 bodies .empty))
  buildReachWithB highPress 0 mask bodies

/-- Erased `GvnTbl` used by the analyzer to track already-hoisted keys and their assigned levels. -/
abbrev PlanTbl := GvnTbl (fun _ => Unit)

/-- Extract the tuple of assigned `Nat` levels from a `PlanTbl` entry. -/
@[expose] def planLevels {ts : List Ty} (xs : Tup (GVal (fun _ => Unit)) ts) : Tup K ts :=
  List.casesOn (motive := fun u => Tup (GVal (fun _ => Unit)) u → Tup K u) ts
    (fun _ => ()) (fun _ _ xs => (xs.1.2, planLevels xs.2)) xs
termination_by structural ts

/-- Allocate fresh `PlanTbl` value-number entries starting at `next`. -/
@[expose] def freshPlanVals (ts : List Ty) (next : Nat) : Tup (GVal (fun _ => Unit)) ts :=
  freshGVals ts (Tup.units ts) next

/-- Push consecutive levels `next, ..., next + k - 1` onto `env` (newest first). -/
@[expose] def pushLevels (k next : Nat) (env : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat)
    (fun _ e => e) (fun _ ih n e => ih (n + 1) (n :: e)) k next env

/-- Push a tuple of levels `Tup K ts` onto `env` (matching `pushTup`). -/
@[expose] def pushTupK {ts : List Ty} (xs : Tup K ts) (env : List Nat) : List Nat :=
  List.casesOn (motive := fun u => Tup K u → List Nat) ts
    (fun _ => env) (fun _ _ xs => pushTupK xs.2 (xs.1 :: env)) xs
termination_by structural ts

/-- Push `k` loop-variant `none` binders onto `senv`. -/
@[expose] def pushNones (k : Nat) (senv : List (Option Nat)) : List (Option Nat) :=
  Nat.rec (motive := fun _ => List (Option Nat) → List (Option Nat))
    (fun e => e) (fun _ ih e => ih (none :: e)) k senv

/-- Push a tuple of invariant `some` levels onto `senv` (matching `pushTup`). -/
@[expose] def pushTupSome {ts : List Ty} (xs : Tup K ts) (senv : List (Option Nat)) :
    List (Option Nat) :=
  List.casesOn (motive := fun u => Tup K u → List (Option Nat)) ts
    (fun _ => senv) (fun _ _ xs => pushTupSome xs.2 (some xs.1 :: senv)) xs
termination_by structural ts

/-- Map a de Bruijn index operand in `TFlat` to its lexical `licmSweep` value number. -/
@[expose] def mapIdxArg (env : List Nat) {t : Ty} (a : Arg K t) : Arg K t :=
  Arg.casesOn a (fun idx => .var ((listGet? env idx).getD 0)) Arg.imm

/-- Tuple companion of `mapIdxArg`. -/
abbrev mapIdxArgs (env : List Nat) {ts : List Ty} : Tup (Arg K) ts → Tup (Arg K) ts :=
  tupMapArg fun _ => mapIdxArg env

/-- Resolve a de Bruijn index operand to an invariant level (`some`) or fail on loop-variant
variables. -/
@[expose] def scanIdxArg (senv : List (Option Nat)) {t : Ty} (a : Arg K t) : Option (Arg K t) :=
  Arg.casesOn a
    (fun idx => Option.casesOn (listGet? senv idx) none fun o => Option.casesOn o none fun lvl =>
      some (.var lvl))
    (fun c => some (.imm c))

/-- Tuple companion of `scanIdxArg`. -/
@[expose] def scanIdxArgs (senv : List (Option Nat)) {ts : List Ty}
    (xs : Tup (Arg K) ts) : Option (Tup (Arg K) ts) :=
  List.casesOn (motive := fun u => Tup (Arg K) u → Option (Tup (Arg K) u)) ts
    (fun _ => some ())
    (fun _ _ xs =>
      Option.casesOn (scanIdxArg senv xs.1) none fun a' =>
        Option.casesOn (scanIdxArgs senv xs.2) none fun as' => some (a', as'))
    xs
termination_by structural ts

/-- State threaded while scanning a loop `.group` for hoistable invariant pure ops. -/
structure ScanState : Type where
  next : Nat
  tbl : PlanTbl
  hoistsRev : List HoistOp

mutual
/-- Scan a `TFlat` inside a loop body, collecting transitively loop-invariant pure total ops on
backedge-reaching paths into `st.hoistsRev` (in reverse topological order). -/
@[expose] def scanTFlat {rs : List Ty} (senv : List (Option Nat)) (rt : ReachTree)
    (tf : TFlat rs) (st : ScanState) : ScanState :=
  TFlat.casesOn (motive_1 := fun _ => ScanState) tf
    (fun {ts} op k =>
      let (reaches, rk) := roRtStep1 rt
      if op.code.isLicmPure then
        match scanIdxArgs senv op.args with
        | some kArgs =>
          match st.tbl.find op.sig ts op.code kArgs with
          | some cached => scanTFlat (pushTupSome (planLevels cached) senv) rk k st
          | none =>
            if reaches then
              let st' : ScanState :=
                ⟨st.next + ts.length,
                  st.tbl.insert op.sig ts op.code kArgs (freshPlanVals ts st.next),
                  ⟨op.sig, ts, op.code, kArgs⟩ :: st.hoistsRev⟩
              scanTFlat (pushTupSome (Tup.levels ts st.next) senv) rk k st'
            else scanTFlat (pushNones ts.length senv) rk k st
        | none => scanTFlat (pushNones ts.length senv) rk k st
      else scanTFlat (pushNones ts.length senv) rk k st)
    (fun _ k => scanTFlat (none :: senv) (roRtStep1 rt).2 k st)
    (fun _ k => scanTFlat (none :: senv) (roRtStep1 rt).2 k st)
    (fun _ _ k => scanTFlat (none :: senv) (roRtStep1 rt).2 k st)
    (fun {_} _ _ k => scanTFlat senv (roRtStep1 rt).2 k st)
    (fun _ {_} bs _ k _ => scanTFlat (pushNones bs.length senv) (roRtStep1 rt).2 k st)
    (fun _ {_} bs _ _ k => scanTFlat (pushNones bs.length senv) (roRtStep1 rt).2 k st)
    (fun _ {_} bs _ k => scanTFlat (pushNones bs.length senv) (roRtStep1 rt).2 k st)
    (fun _ _ bs _ k => scanTFlat (pushNones bs.length senv) (roRtStep1 rt).2 k st)
    (fun _ t e =>
      let dflt : ReachTree × ReachTree := (.leaf false, .leaf false)
      let p := ReachTree.casesOn (motive_1 := fun _ => ReachTree × ReachTree) rt
        (fun _ => dflt) (fun _ _ => dflt) (fun _ rt1 rt2 => (rt1, rt2)) (fun _ _ _ => dflt)
      scanTFlat senv p.2 e (scanTFlat senv p.1 t st))
    (fun {_} _ _ => st)
    (fun _ => st)
    (fun _ {_} _ => st)
    st
    (fun {_} bodies k =>
      let dflt : ReachBlocks × ReachTree := (.nil, .leaf false)
      let p := ReachTree.casesOn (motive_1 := fun _ => ReachBlocks × ReachTree) rt
        (fun _ => dflt) (fun _ _ => dflt) (fun _ _ _ => dflt) (fun _ rbs rk => (rbs, rk))
      scanTFlat senv p.2 k (scanTBlocksAll senv p.1 bodies st))
termination_by structural tf

/-- Scan every block of a nested `.group` inside an enclosing loop body. -/
@[expose] def scanTBlocksAll {rs : List Ty} (senv : List (Option Nat))
    {sig : List (List Ty)} (rbs : ReachBlocks) (tb : TBlocks rs sig) (st : ScanState) : ScanState :=
  TBlocks.casesOn (motive_2 := fun _ _ => ScanState) tb st
    (fun {ts} {_} b bs =>
      let p := ReachBlocks.casesOn (motive_2 := fun _ => ReachTree × ReachBlocks) rbs
        (.leaf false, .nil) fun rh rt => (rh, rt)
      scanTBlocksAll senv p.2 bs (scanTFlat (pushNones ts.length senv) p.1 b st))
termination_by structural tb
end

/-- Scan only the looping blocks (`loopMask`) of the current loop `.group`. -/
@[expose] def scanLoopBlocks (loopMask : List Nat) {rs : List Ty} (senv : List (Option Nat))
    {sig : List (List Ty)} (rbs : ReachBlocks) (tb : TBlocks rs sig) (st : ScanState) : ScanState :=
  TBlocks.casesOn (motive_2 := fun _ _ => ScanState) tb st
    (fun {ts} {sig'} b bs =>
      let p := ReachBlocks.casesOn (motive_2 := fun _ => ReachTree × ReachBlocks) rbs
        (.leaf false, .nil) fun rh rt => (rh, rt)
      let st1 :=
        if loopMask.contains sig'.length then scanTFlat (pushNones ts.length senv) p.1 b st else st
      scanLoopBlocks loopMask senv p.2 bs st1)
termination_by structural tb

mutual
/-- Top-down hoist planner over `TFlat rs`, mirroring `licmSweep`'s exact value numbering so
outer-loop hoists propagate cleanly into nested loops. -/
@[expose] def analyzeTFlat {rs : List Ty} (next : Nat) (env : List Nat) (tbl : PlanTbl)
    (tf : TFlat rs) : HoistPlan :=
  TFlat.casesOn (motive_1 := fun _ => HoistPlan) tf
    (fun {ts} op k =>
      match tbl.find op.sig ts op.code (mapIdxArgs env op.args) with
      | some cached => .node1 (analyzeTFlat next (pushTupK (planLevels cached) env) tbl k)
      | none => .node1 (analyzeTFlat (next + ts.length) (pushLevels ts.length next env) tbl k))
    (fun _ k => .node1 (analyzeTFlat (next + 1) (next :: env) tbl k))
    (fun _ k => .node1 (analyzeTFlat (next + 1) (next :: env) tbl k))
    (fun _ _ k => .node1 (analyzeTFlat (next + 1) (next :: env) tbl k))
    (fun {_} _ _ k => .node1 (analyzeTFlat next env tbl k))
    (fun _ {_} bs _ k _ =>
      .node1 (analyzeTFlat (next + bs.length) (pushLevels bs.length next env) tbl k))
    (fun _ {_} bs _ _ k =>
      .node1 (analyzeTFlat (next + bs.length) (pushLevels bs.length next env) tbl k))
    (fun _ {_} bs _ k =>
      .node1 (analyzeTFlat (next + bs.length) (pushLevels bs.length next env) tbl k))
    (fun _ _ ts body k =>
      .node2 (analyzeTFlat (next + 1) (next :: env) tbl body)
        (analyzeTFlat (next + ts.length) (pushLevels ts.length next env) tbl k))
    (fun _ t e => .node2 (analyzeTFlat next env tbl t) (analyzeTFlat next env tbl e))
    (fun {_} _ _ => .leaf)
    (fun _ => .leaf)
    (fun _ {_} _ => .leaf)
    .leaf
    (fun {_} bodies k =>
      let loopMask := computeLoopMask bodies
      if loopMask.isEmpty then
        .groupNode [] (analyzeTBlocks next env tbl bodies) (analyzeTFlat next env tbl k)
      else
        let rbs := (buildReachB loopMask bodies).2
        let st := scanLoopBlocks loopMask (env.map some) rbs bodies ⟨next, tbl, []⟩
        .groupNode st.hoistsRev.reverse (analyzeTBlocks st.next env st.tbl bodies)
          (analyzeTFlat st.next env st.tbl k))
termination_by structural tf

/-- Block-list companion of `analyzeTFlat`. -/
@[expose] def analyzeTBlocks {rs : List Ty} (next : Nat) (env : List Nat) (tbl : PlanTbl)
    {sig : List (List Ty)} (tb : TBlocks rs sig) : HoistBlocks :=
  TBlocks.casesOn (motive_2 := fun _ _ => HoistBlocks) tb .nil
    (fun {ts} {_} b bs =>
      .cons (analyzeTFlat (next + ts.length) (pushLevels ts.length next env) tbl b)
        (analyzeTBlocks next env tbl bs))
termination_by structural tb
end

/-- Compute the top-level `HoistPlan` for a reified function body with `nParams` parameters. -/
@[expose] def buildHoistPlan {rs : List Ty} (nParams : Nat) (tf : TFlat rs) : HoistPlan :=
  analyzeTFlat nParams (pushLevels nParams 0 []) .empty tf

end Licm

/-! ## Phase 2 (verified): PHOAS lexical binder environment and checked rewriter -/

/-- Lexical environment mapping value-number levels `Nat` to bound PHOAS variables. -/
abbrev VEnv (V : Ty → Type) := Trie ((t : Ty) × V t)

/-- Insert a tuple of bound variables into `env` at consecutive levels starting at `next`. -/
@[expose] def envInsertTup {V : Ty → Type} {ts : List Ty}
    (env : VEnv V) (next : Nat) (xs : Tup V ts) : VEnv V :=
  List.casesOn (motive := fun u => Tup V u → VEnv V) ts (fun _ => env)
    (fun t _ xs => envInsertTup (env.insert next ⟨t, xs.1⟩) (next + 1) xs.2) xs
termination_by structural ts

/-- Resolve a symbolic operand `Arg K t` against the lexical variable environment `env`. -/
@[expose] def resolveArg {V : Ty → Type} (env : VEnv V) {t : Ty} (a : Arg K t) : Option (Arg V t) :=
  Arg.casesOn a
    (fun lvl =>
      match env.find? lvl with | some ⟨t', v⟩ => (castTy t' t v).map Arg.var | none => none)
    (fun c => some (.imm c))

set_option backward.match.sparseCases true in
/-- Tuple companion of `resolveArg`. -/
@[expose] def resolveArgs {V : Ty → Type} (env : VEnv V) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup (Arg V) ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match resolveArg env a, resolveArgs env as with
    | some a', some as' => some (a', as')
    | _, _ => none

/-- Emit a validated prefix of hoisted pure-total `.let_` bindings before a `.group`, extending
`next`, `env`, and `tbl` lexically for `cont`. Any invalid, duplicate, or out-of-scope entry in
`hoists` is safely skipped. -/
@[expose] def emitHoists {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hoists : List HoistOp) (next : Nat) (env : VEnv V) (tbl : GvnTbl V)
    (cont : Nat → VEnv V → GvnTbl V → Expr V L rs) : Expr V L rs :=
  List.casesOn hoists (cont next env tbl) fun h rest =>
    let skip (_ : Unit) := emitHoists rest next env tbl cont
    if h.code.isLicmPure then
      match tbl.find h.sig h.ts h.code h.args with
      | some _ => skip ()
      | none =>
        match resolveArgs env h.args with
        | some vArgs =>
          .let_ ⟨h.code, vArgs⟩ fun xs =>
            emitHoists rest (next + h.ts.length) (envInsertTup env next xs)
              (tbl.insert h.sig h.ts h.code h.args (freshGVals h.ts xs next)) cont
        | none => skip ()
    else skip ()
termination_by structural hoists

mutual
/-- Verified PHOAS LICM sweep: emits validated `HoistOp` prefixes before `.group` nodes and
replaces matching pure-total `.let_` bindings inside loops via `tbl`. -/
@[expose] def licmSweep {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (env : VEnv V) (tbl : GvnTbl V) (plan : HoistPlan) :
    Expr (GVal V) L rs → Expr V L rs
  | .let_ (ts := ts) op k =>
    let kPlan := plan.child1
    Option.casesOn (tbl.find op.sig ts op.code (tupGKey op.args))
      (.let_ ⟨op.code, tupGOut op.args⟩ fun xs =>
        licmSweep (next + ts.length) (envInsertTup env next xs) tbl kPlan
          (k (freshGVals ts xs next)))
      (fun cached => licmSweep next env tbl kPlan (k cached))
  | .roAddr sym k =>
    .roAddr sym fun p =>
      licmSweep (next + 1) (env.insert next ⟨i64, p⟩) tbl plan.child1 (k (p, next))
  | .fnAddr sym k =>
    .fnAddr sym fun p =>
      licmSweep (next + 1) (env.insert next ⟨i64, p⟩) tbl plan.child1 (k (p, next))
  | .load t a k =>
    .load t a.gout fun v =>
      licmSweep (next + 1) (env.insert next ⟨t, v⟩) tbl plan.child1 (k (v, next))
  | .store v a k => .store v.gout a.gout (licmSweep next env tbl plan.child1 k)
  | .call f (bs := bs) (hint := h) args k =>
    .call f (hint := h) (tupGOut args) fun xs =>
      licmSweep (next + bs.length) (envInsertTup env next xs) tbl plan.child1
        (k (freshGVals bs xs next))
  | .callTable ctbl (bs := bs) idx args k =>
    .callTable ctbl idx.gout (tupGOut args) fun xs =>
      licmSweep (next + bs.length) (envInsertTup env next xs) tbl plan.child1
        (k (freshGVals bs xs next))
  | .callInd (bs := bs) fn args k =>
    .callInd fn.gout (tupGOut args) fun xs =>
      licmSweep (next + bs.length) (envInsertTup env next xs) tbl plan.child1
        (k (freshGVals bs xs next))
  | .stackalloc size align (ts := ts) body k =>
    let p := plan.child2
    .stackalloc size align
      (fun v d => licmSweep (next + 1) (env.insert next ⟨i64, v⟩) tbl p.1 (body (v, next) d))
      (fun xs => licmSweep (next + ts.length) (envInsertTup env next xs) tbl p.2
        (k (freshGVals ts xs next)))
  | .jnz c t e =>
    let p := plan.child2
    .jnz c.gout (licmSweep next env tbl p.1 t) (licmSweep next env tbl p.2 e)
  | .jump j args => .jump j (tupGOut args)
  | .ret vs => .ret (tupGOut vs)
  | .exit f args => .exit f (tupGOut args)
  | .hlt => .hlt
  | .group bodies k =>
    let p := plan.groupParts
    emitHoists p.1 next env tbl fun next' env' tbl' =>
      .group (fun Js => licmSweepB next' env' tbl' p.2.1 (bodies Js))
        (fun Js => licmSweep next' env' tbl' p.2.2 (k Js))

/-- Block-list companion of `licmSweep`. -/
@[expose] def licmSweepB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (env : VEnv V) (tbl : GvnTbl V) (bsPlan : HoistBlocks) :
    {sig : List (List Ty)} → Blocks (GVal V) L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    let p := bsPlan.uncons
    .cons (fun xs => licmSweep (next + ts.length) (envInsertTup env next xs) tbl p.1
      (b (freshGVals ts xs next)))
      (licmSweepB next env tbl p.2 bs)
end

/-! ## Read-only loop load hoisting and dominating load forwarding -/

/-- A hoisted read-only load descriptor (`load ty addr`) with outer level address `addr`. -/
structure HoistLoad : Type where
  ty : Ty
  addr : Arg K (.bits 64)

mutual
/-- Structural plan for read-only loop load hoisting and dominating load forwarding. -/
inductive RoPlan : Type
  | leaf : RoPlan
  | node1 (k : RoPlan) : RoPlan
  | fwdLoad (lvl : Nat) (k : RoPlan) : RoPlan
  | node2 (t e : RoPlan) : RoPlan
  | groupNode (hoists : List HoistLoad) (bs : RoBlocks) (k : RoPlan) : RoPlan

/-- Block-list companion of `RoPlan`. -/
inductive RoBlocks : Type
  | nil : RoBlocks
  | cons (hd : RoPlan) (tl : RoBlocks) : RoBlocks
end

@[expose] def RoPlan.child1 (p : RoPlan) : RoPlan :=
  RoPlan.casesOn (motive_1 := fun _ => RoPlan) p
    .leaf (fun k => k) (fun _ _ => .leaf) (fun _ _ => .leaf) (fun _ _ _ => .leaf)

@[expose] def RoPlan.childLoad (p : RoPlan) : RoPlan :=
  RoPlan.casesOn (motive_1 := fun _ => RoPlan) p
    .leaf (fun k => k) (fun _ k => k) (fun _ _ => .leaf) (fun _ _ _ => .leaf)

@[expose] def RoPlan.child2 (p : RoPlan) : RoPlan × RoPlan :=
  let dflt : RoPlan × RoPlan := (.leaf, .leaf)
  RoPlan.casesOn (motive_1 := fun _ => RoPlan × RoPlan) p
    dflt (fun _ => dflt) (fun _ _ => dflt) (fun pt pe => (pt, pe)) (fun _ _ _ => dflt)

@[expose] def RoPlan.groupParts (p : RoPlan) : List HoistLoad × RoBlocks × RoPlan :=
  let dflt : List HoistLoad × RoBlocks × RoPlan := ([], .nil, .leaf)
  RoPlan.casesOn (motive_1 := fun _ => List HoistLoad × RoBlocks × RoPlan) p
    dflt (fun _ => dflt) (fun _ _ => dflt) (fun _ _ => dflt) (fun hs bsP kP => (hs, bsP, kP))

@[expose] def RoBlocks.uncons (bs : RoBlocks) : RoPlan × RoBlocks :=
  RoBlocks.casesOn (motive_2 := fun _ => RoPlan × RoBlocks) bs
    (.leaf, .nil) (fun hd tl => (hd, tl))

mutual
/-- True iff `p` performs at least one load hoist or forwarded load. -/
@[expose] def RoPlan.hasChanges (p : RoPlan) : Bool :=
  RoPlan.casesOn (motive_1 := fun _ => Bool) p
    false (fun k => k.hasChanges) (fun _ _ => true)
    (fun t e => t.hasChanges || e.hasChanges)
    (fun hs bs k => !hs.isEmpty || bs.hasChanges || k.hasChanges)
termination_by structural p

/-- Block-list companion of `RoPlan.hasChanges`. -/
@[expose] def RoBlocks.hasChanges (bs : RoBlocks) : Bool :=
  RoBlocks.casesOn (motive_2 := fun _ => Bool) bs
    false (fun hd tl => hd.hasChanges || tl.hasChanges)
termination_by structural bs
end

namespace Licm

/-- Maximum outer live-in variables for hoisting guaranteed header loads into preheader. -/
@[expose] def roLoadPressCap : Nat := 12

/-- True iff `tf` contains no `.jump j` with `lo ≤ j ∧ j < hi`. -/
@[expose] def noJumpInRange (lo hi : Nat) {rs : List Ty} (tf : TFlat rs) : Bool :=
  allJumps (fun d j => !(Nat.ble (lo + d) j && Nat.blt j (hi + d))) 0 tf

/-- Block-list companion of `noJumpInRange`. -/
@[expose] def noJumpInRangeB (lo hi : Nat) {rs : List Ty} {sig : List (List Ty)}
    (tb : TBlocks rs sig) : Bool :=
  allJumpsB (fun d j => !(Nat.ble (lo + d) j && Nat.blt j (hi + d))) 0 tb

mutual
/-- True iff no `.store` or `.call` in `tf` can reach a `.jump j` with `lo ≤ j ∧ j < hi`. -/
@[expose] def memCleanReaches (lo hi : Nat) {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k => memCleanReaches lo hi k
  | .roAddr _ k => memCleanReaches lo hi k
  | .fnAddr _ k => memCleanReaches lo hi k
  | .load _ _ k => memCleanReaches lo hi k
  | .store _ _ k => noJumpInRange lo hi k
  | .call _ _ _ k _ => noJumpInRange lo hi k
  | .callTable _ _ _ _ k => noJumpInRange lo hi k
  | .callInd _ _ _ k => noJumpInRange lo hi k
  | .stackalloc _ _ _ _ k => noJumpInRange lo hi k
  | .jnz _ t e => memCleanReaches lo hi t && memCleanReaches lo hi e
  | .jump _ _ => true
  | .ret _ => true
  | .exit _ _ => true
  | .hlt => true
  | .group (sig := sig) bodies k =>
    let lo' := lo + sig.length
    let hi' := hi + sig.length
    if noJumpInRangeB lo' hi' bodies && noJumpInRange lo' hi' k then true
    else memCleanReachesB 0 hi' bodies && memCleanReaches 0 hi' k

/-- Block-list companion of `memCleanReaches`. -/
@[expose] def memCleanReachesB (lo hi : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => memCleanReaches lo hi b && memCleanReachesB lo hi bs
end

/-- Lookup `(t, addrLvl)` in `ldTbl : List (Ty × Nat × Nat)` (`(t, addrLvl, valLvl)`). -/
@[expose] def lookupLd (t : Ty) (alvl : Nat) (xs : List (Ty × Nat × Nat)) : Option Nat :=
  List.casesOn xs none fun p rest =>
    if p.1 == t && p.2.1 == alvl then some p.2.2 else lookupLd t alvl rest
termination_by structural xs

/-- Map a `.bits 64` address arg through `senv` (outer levels or `none` for local/variant). -/
abbrev mapRoAddr (senv : List (Option Nat)) : Arg K (.bits 64) → Option (Arg K (.bits 64)) :=
  scanIdxArg senv

/-- Collect safe invariant loads along a straight-line prefix (`isLicmPure` `.let_` + invariant
`.load`s), stopping at any branch/mem-op/variant-load or non-pure op, returning
`(hoists, newLdTbl, endJump?)`. -/
@[expose] def scanPrefixLoads (cap : Nat) (next : Nat) (senv : List (Option Nat))
    (ldTbl : List (Ty × Nat × Nat)) {rs : List Ty} (tf : TFlat rs) :
    List HoistLoad × List (Ty × Nat × Nat) × Option Nat :=
  let stop : List HoistLoad × List (Ty × Nat × Nat) × Option Nat := ([], ldTbl, none)
  TFlat.casesOn (motive_1 := fun _ => List HoistLoad × List (Ty × Nat × Nat) × Option Nat) tf
    (fun {ts} op k =>
      if op.code.isLicmPure then scanPrefixLoads cap next (pushNones ts.length senv) ldTbl k
      else stop)
    (fun _ _ => stop)
    (fun _ _ => stop)
    (fun t a k =>
      Option.casesOn (mapRoAddr senv a) stop fun ka =>
        let already? : Option Nat :=
          Arg.casesOn ka (fun alvl => lookupLd t alvl ldTbl) (fun _ => none)
        match already? with
        | some vlvl => scanPrefixLoads cap next (some vlvl :: senv) ldTbl k
        | none =>
          if Nat.ble cap 0 then stop
          else
            let ldTbl' : List (Ty × Nat × Nat) :=
              Arg.casesOn ka (fun alvl => (t, alvl, next) :: ldTbl) (fun _ => ldTbl)
            let r := scanPrefixLoads (cap - 1) (next + 1) (some next :: senv) ldTbl' k
            (⟨t, ka⟩ :: r.1, r.2))
    (fun {_} _ _ _ => stop)
    (fun _ {_} _ _ _ _ => stop)
    (fun _ {_} _ _ _ _ => stop)
    (fun _ {_} _ _ _ => stop)
    (fun _ _ _ _ _ => stop)
    (fun _ _ _ => stop)
    (fun {_} i _ => ([], ldTbl, some i))
    (fun _ => stop)
    (fun _ {_} _ => stop)
    stop
    (fun {_} _ _ => stop)
termination_by structural tf

/-- Extract `block[idx]` from `TBlocks` with its outer parameter binder count. -/
@[expose] def getBlock? {rs : List Ty} {sig : List (List Ty)}
    (tb : TBlocks rs sig) (idx : Nat) : Option (Nat × TFlat rs) :=
  TBlocks.casesOn (motive_2 := fun _ _ => Option (Nat × TFlat rs)) tb none
    (fun {ts} {_} b bs => Nat.casesOn idx (some (ts.length, b)) fun n => getBlock? bs n)
termination_by structural tb

/-- Step optional `ReachTree` across a single straight-line constructor. -/
@[expose] def roStepLoop1 (inLoop : Option ReachTree) : Option ReachTree :=
  inLoop.map fun rt => (roRtStep1 rt).2

/-- Plan read-only prefix load hoists for a clean loop `.group`, hoisting from entry `k` and
(when budget remains and `k` jumps directly to a local block) from that target block. -/
@[expose] def planGroupRoHoists {rs : List Ty} {sig : List (List Ty)}
    (lowPress : Bool) (budget next : Nat) (env : List Nat) (ldTbl : List (Ty × Nat × Nat))
    (bodies : TBlocks rs sig) (k : TFlat rs) : List HoistLoad × List (Ty × Nat × Nat) :=
  if !lowPress then ([], ldTbl)
  else
    let senv := env.map some
    let (hsE, ldE, jmp?) := scanPrefixLoads budget next senv ldTbl k
    let rem := budget - hsE.length
    let getBlk := fun j =>
      if Nat.blt j sig.length then getBlock? bodies (sig.length - 1 - j) else none
    let (hsB, ldB) :=
      if Nat.blt 0 rem then
        Option.casesOn (jmp?.bind getBlk) ([], ldE) fun pb =>
          let r := scanPrefixLoads rem (next + hsE.length) (pushNones pb.1 senv) ldE pb.2
          (r.1, r.2.1)
      else ([], ldE)
    (hsE ++ hsB, ldB)

mutual
/-- Top-down read-only loop load hoist and dominating load forwarding planner.
When `inLoop` is `some rt`, forwards `ldTbl` hits only when `rt` can reach a backedge
so cold exit paths never extend live ranges across the loop. -/
@[expose] def analyzeRoTFlat {rs : List Ty} (next : Nat) (env : List Nat)
    (ldTbl : List (Ty × Nat × Nat)) (inLoop : Option ReachTree) : TFlat rs → RoPlan
  | .let_ (ts := ts) _ k =>
    .node1 (analyzeRoTFlat (next + ts.length) (pushLevels ts.length next env)
      ldTbl (roStepLoop1 inLoop) k)
  | .roAddr _ k =>
    .node1 (analyzeRoTFlat (next + 1) (next :: env) ldTbl (roStepLoop1 inLoop) k)
  | .fnAddr _ k =>
    .node1 (analyzeRoTFlat (next + 1) (next :: env) ldTbl (roStepLoop1 inLoop) k)
  | .load t a k =>
    let p : Bool × Option ReachTree := Option.casesOn inLoop (true, none) fun rt =>
      let r := roRtStep1 rt; (r.1, some r.2)
    let alvl? : Option Nat := Arg.casesOn a (fun idx => listGet? env idx) (fun _ => none)
    match if p.1 then alvl?.bind (fun alvl => lookupLd t alvl ldTbl) else none with
    | some vlvl => .fwdLoad vlvl (analyzeRoTFlat next (vlvl :: env) ldTbl p.2 k)
    | none =>
      let ldTbl' := match alvl? with | some alvl => (t, alvl, next) :: ldTbl | none => ldTbl
      .node1 (analyzeRoTFlat (next + 1) (next :: env) ldTbl' p.2 k)
  | .store _ _ k => .node1 (analyzeRoTFlat next env [] (roStepLoop1 inLoop) k)
  | .call _ (bs := bs) _ k _ =>
    .node1 (analyzeRoTFlat (next + bs.length) (pushLevels bs.length next env) []
      (roStepLoop1 inLoop) k)
  | .callTable _ (bs := bs) _ _ k =>
    .node1 (analyzeRoTFlat (next + bs.length) (pushLevels bs.length next env) []
      (roStepLoop1 inLoop) k)
  | .callInd _ (bs := bs) _ k =>
    .node1 (analyzeRoTFlat (next + bs.length) (pushLevels bs.length next env) []
      (roStepLoop1 inLoop) k)
  | .stackalloc _ _ ts body k =>
    .node2 (analyzeRoTFlat (next + 1) (next :: env) [] none body)
      (analyzeRoTFlat (next + ts.length) (pushLevels ts.length next env) []
        (roStepLoop1 inLoop) k)
  | .jnz _ t e =>
    let dflt : Option ReachTree × Option ReachTree := (some (.leaf false), some (.leaf false))
    let p : Option ReachTree × Option ReachTree := Option.casesOn inLoop (none, none) fun rt =>
      ReachTree.casesOn (motive_1 := fun _ => Option ReachTree × Option ReachTree) rt
        (fun _ => dflt) (fun _ _ => dflt) (fun _ r1 r2 => (some r1, some r2)) (fun _ _ _ => dflt)
    .node2 (analyzeRoTFlat next env ldTbl p.1 t) (analyzeRoTFlat next env ldTbl p.2 e)
  | .jump _ _ => .leaf
  | .ret _ => .leaf
  | .exit _ _ => .leaf
  | .hlt => .leaf
  | .group (sig := sig) bodies k =>
    let loopMask := computeLoopMask bodies
    let inK := inLoop.map fun rt =>
      ReachTree.casesOn (motive_1 := fun _ => ReachTree) rt
        (fun _ => .leaf false) (fun _ _ => .leaf false)
        (fun _ _ _ => .leaf false) (fun _ _ rk => rk)
    let cleanGroup :=
      Nat.blt 0 sig.length && memCleanReachesB 0 sig.length bodies && memCleanReaches 0 sig.length k
    if !cleanGroup then
      .groupNode [] (analyzeRoTBlocks next env [] .nil false bodies)
        (analyzeRoTFlat next env ldTbl inK k)
    else if loopMask.isEmpty then
      let rbsSub : ReachBlocks := Option.casesOn inLoop .nil fun rt =>
        ReachTree.casesOn (motive_1 := fun _ => ReachBlocks) rt
          (fun _ => .nil) (fun _ _ => .nil) (fun _ _ _ => .nil) (fun _ rbs _ => rbs)
      .groupNode [] (analyzeRoTBlocks next env ldTbl rbsSub inLoop.isSome bodies)
        (analyzeRoTFlat next env ldTbl inK k)
    else
      let outerCard := trieCard (collectOuterB 0 bodies .empty)
      let lowPress := Nat.blt outerCard roLoadPressCap
      let budget := if lowPress then roLoadPressCap - outerCard else 0
      let (hoists, ldB) := planGroupRoHoists lowPress budget next env ldTbl bodies k
      let next' := next + hoists.length
      let rbsLoop := (buildReachWithB false 0 loopMask bodies).2
      .groupNode hoists
        (analyzeRoTBlocks next' env (if lowPress then ldB else []) rbsLoop true bodies)
        (analyzeRoTFlat next' env ldB inK k)

/-- Block-list companion of `analyzeRoTFlat`. -/
@[expose] def analyzeRoTBlocks {rs : List Ty} (next : Nat) (env : List Nat)
    (ldTbl : List (Ty × Nat × Nat)) (rbs : ReachBlocks) (gateReach : Bool) :
    {sig : List (List Ty)} → TBlocks rs sig → RoBlocks
  | _, .nil => .nil
  | ts :: _, .cons b bs =>
    let p := ReachBlocks.casesOn (motive_2 := fun _ => ReachTree × ReachBlocks) rbs
      (.leaf false, .nil) fun rh rtl => (rh, rtl)
    .cons (analyzeRoTFlat (next + ts.length) (pushLevels ts.length next env) ldTbl
        (if gateReach then some p.1 else none) b)
      (analyzeRoTBlocks next env ldTbl p.2 gateReach bs)
end

/-- Compute the `RoPlan` for a reified function body with `nParams` parameters. -/
@[expose] def buildRoPlan {rs : List Ty} (nParams : Nat) (tf : TFlat rs) : RoPlan :=
  analyzeRoTFlat nParams (pushLevels nParams 0 []) [] none tf

end Licm

/-- Emit hoisted `.load`s before a clean `.group`. -/
@[expose] def emitRoHoists {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hoists : List HoistLoad) (next : Nat) (env : VEnv V)
    (cont : Nat → VEnv V → Expr V L rs) : Expr V L rs :=
  List.casesOn hoists (cont next env) fun h rest =>
    match resolveArg env h.addr with
    | some va =>
      .load h.ty va fun v => emitRoHoists rest (next + 1) (env.insert next ⟨h.ty, v⟩) cont
    | none => emitRoHoists rest next env cont
termination_by structural hoists

mutual
/-- Apply a `RoPlan` over `Expr V L rs`, hoisting safe loads and forwarding dominated loads. -/
@[expose] def roSweep {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (env : VEnv V) (plan : RoPlan) : Expr V L rs → Expr V L rs
  | .let_ (ts := ts) op k =>
    .let_ op fun xs => roSweep (next + ts.length) (envInsertTup env next xs) plan.child1 (k xs)
  | .roAddr sym k =>
    .roAddr sym fun p => roSweep (next + 1) (env.insert next ⟨i64, p⟩) plan.child1 (k p)
  | .fnAddr sym k =>
    .fnAddr sym fun p => roSweep (next + 1) (env.insert next ⟨i64, p⟩) plan.child1 (k p)
  | .load t a k =>
    let emit kPlan := .load t a fun v => roSweep (next + 1) (env.insert next ⟨t, v⟩) kPlan (k v)
    RoPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan
      (emit plan.child1)
      (fun _ => emit plan.child1)
      (fun lvl kPlan =>
        match env.find? lvl with
        | some ⟨t', v⟩ => if h : t' = t then roSweep next env kPlan (k (h ▸ v)) else emit kPlan
        | none => emit kPlan)
      (fun _ _ => emit plan.child1)
      (fun _ _ _ => emit plan.child1)
  | .store v a k => .store v a (roSweep next env plan.child1 k)
  | .call f (bs := bs) (hint := h) args k =>
    .call f (hint := h) args fun xs =>
      roSweep (next + bs.length) (envInsertTup env next xs) plan.child1 (k xs)
  | .callTable ctbl (bs := bs) idx args k =>
    .callTable ctbl idx args fun xs =>
      roSweep (next + bs.length) (envInsertTup env next xs) plan.child1 (k xs)
  | .callInd (bs := bs) fn args k =>
    .callInd fn args fun xs =>
      roSweep (next + bs.length) (envInsertTup env next xs) plan.child1 (k xs)
  | .stackalloc size align (ts := ts) body k =>
    let p := plan.child2
    .stackalloc size align
      (fun v d => roSweep (next + 1) (env.insert next ⟨i64, v⟩) p.1 (body v d))
      (fun xs => roSweep (next + ts.length) (envInsertTup env next xs) p.2 (k xs))
  | .jnz c t e =>
    let p := plan.child2
    .jnz c (roSweep next env p.1 t) (roSweep next env p.2 e)
  | .jump lbl args => .jump lbl args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
    let p := plan.groupParts
    emitRoHoists p.1 next env fun next' env' =>
      .group (fun Js => roSweepB next' env' p.2.1 (bodies Js))
        (fun Js => roSweep next' env' p.2.2 (k Js))

/-- Block-list companion of `roSweep`. -/
@[expose] def roSweepB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (env : VEnv V) (plan : RoBlocks) :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | ts :: _, .cons b bs =>
    let p := plan.uncons
    .cons (fun xs => roSweep (next + ts.length) (envInsertTup env next xs) p.1 (b xs))
      (roSweepB next env p.2 bs)
end

/-- Run pure Loop-Invariant Code Motion (`LICM`) on a closed function `Func`. -/
@[expose] def Func.licmPure {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let plan := Licm.buildHoistPlan as.length (reifyFunc f)
  if plan.hasHoists then
    fun V L xs =>
      licmSweep as.length (envInsertTup .empty 0 xs) .empty plan
        (f (GVal V) L (freshGVals as xs 0))
  else
    f

/-- Run Loop-Invariant Code Motion (`LICM`) on a closed function `Func`: pure invariant hoisting,
read-only loop load hoisting/forwarding, and a follow-up pure pass when loads move. -/
@[expose] def Func.licm {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let f1 := f.licmPure
  let plan := Licm.buildRoPlan as.length (reifyFunc f1)
  if plan.hasChanges then
    let f2 : Func as rs :=
      fun V L xs => roSweep as.length (envInsertTup .empty 0 xs) plan (f1 V L xs)
    f2.licmPure
  else
    f1

/-- Run Loop-Invariant Code Motion (`LICM`) on a named function `Fn`. -/
@[expose] def Fn.licm (fn : Fn) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.licm fn.body⟩

end LeanQbe.T
