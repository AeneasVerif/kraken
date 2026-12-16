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
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T

namespace SgpImpl

/-! ## Structured simplification plan tree (`SimpPlan`) -/

/-- Planned transformation for a single `.group` node. -/
inductive GroupAct : Type
  | unwrap
  | splice (idx : Nat)
  | filter (keep : List Bool)

mutual
/-- Structural simplification plan tree mirroring an `Expr`. -/
inductive SimpPlan : Type
  | leaf
  | node1 (k : SimpPlan)
  | node2 (t e : SimpPlan)
  | group (act : GroupAct) (bs : SimpPlanB) (k : SimpPlan)

/-- Structural simplification plan list mirroring `Blocks`. -/
inductive SimpPlanB : Type
  | nil
  | cons (b : SimpPlan) (bs : SimpPlanB)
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
  else Option.casesOn (m.trie.find? lvl)
    ⟨m.trie.insert lvl cnt, lvl :: m.keys, m.card + 1⟩
    fun cur => ⟨m.trie.insert lvl (cur + cnt), m.keys, m.card⟩

/-- Erase all label levels in `[lo, lo + len)` from `m`. -/
def JumpMap.eraseRange (m : JumpMap) (lo len : Nat) : JumpMap :=
  if m.card == 0 || len == 0 then m
  else
    let fallback (_ : Unit) : JumpMap :=
      let go : Nat → Trie Nat → Nat → Trie Nat :=
        Nat.rec (fun t _ => t) fun _ ih t cur =>
          let t' := if (t.find? cur).isSome then t.erase cur else t
          ih t' (cur + 1)
      ⟨go len m.trie lo, m.keys, m.card⟩
    List.casesOn m.keys (fallback ()) fun k rest =>
      List.casesOn rest (if lo ≤ k && k < lo + len then .empty else m) fun _ _ => fallback ()

/-- Small-to-large additive merge of two `JumpMap`s. -/
def JumpMap.merge (a b : JumpMap) : JumpMap :=
  if a.card == 0 then b
  else if b.card == 0 then a
  else
    let (small, big) := if a.card ≤ b.card then (a, b) else (b, a)
    small.keys.foldl (fun acc k =>
      Option.casesOn (small.trie.find? k) acc fun c => acc.add k c) big

/-- Collect local label levels in `[lo, lo + len)` with nonzero jump count in `m`. -/
def collectLocal (lo len : Nat) (m : JumpMap) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat)
    (fun _ acc => acc)
    (fun _ ih cur acc =>
      let acc' := if m.get cur > 0 then cur :: acc else acc
      ih (cur + 1) acc')
    len lo []

/-- Exact post-simplification bottom-up summary of a `TFlat` subtree. -/
structure PlanInfo where
  jumps : JumpMap
  size : Nat
  tailJump : Option (Nat × List Ty)
  changed : Bool

/-- Build `(blockId, localSuccs)` adjacency list from precomputed block summaries. -/
def buildAdj (lo len : Nat) (id : Nat) (bis : List (List Ty × PlanInfo)) :
    List (Nat × List Nat) :=
  List.casesOn bis [] fun p rest =>
    (id, collectLocal lo len p.2.jumps) :: buildAdj lo len (id + 1) rest

/-- Build the boolean keep mask and kept block indices in positional order `0 .. len - 1`. -/
def buildKeepInfo (nl : Nat) (reach : List Nat) (idx : Nat)
    (bis : List (List Ty × PlanInfo)) : List Bool × List Nat :=
  List.casesOn bis ([], []) fun _ rest =>
    let r := buildKeepInfo nl reach (idx + 1) rest
    if reach.contains (nl + idx) then (true :: r.1, idx :: r.2)
    else (false :: r.1, r.2)

/-- Merge `jumps`, sum `size`, and OR `changed` across all kept blocks. -/
def mergeKeptBlocks (nl len : Nat) (ks : List Bool) (bis : List (List Ty × PlanInfo))
    (jAcc : JumpMap) (sAcc : Nat) (cAcc : Bool) : JumpMap × Nat × Bool :=
  List.casesOn ks (jAcc, sAcc, cAcc) fun k ks' =>
    List.casesOn bis (jAcc, sAcc, cAcc) fun p rest =>
      Bool.casesOn k
        (mergeKeptBlocks nl len ks' rest jAcc sAcc true)
        (mergeKeptBlocks nl len ks' rest (jAcc.merge (p.2.jumps.eraseRange nl len))
          (sAcc + p.2.size) (cAcc || p.2.changed))

/-- Look up the `idx`-th `(ts, PlanInfo)` entry from a block summary list. -/
def getBlockInfo? (idx : Nat) (bis : List (List Ty × PlanInfo)) : Option (List Ty × PlanInfo) :=
  List.casesOn bis none fun x rest =>
    Nat.casesOn idx (some x) fun n' => getBlockInfo? n' rest

/-- Decide the `GroupAct` and post-simplification `PlanInfo` for a `.group` node. -/
def decideGroup (nl : Nat) (sig : List (List Ty))
    (pbs : SimpPlanB) (bis : List (List Ty × PlanInfo))
    (pk : SimpPlan) (ik : PlanInfo) : SimpPlan × PlanInfo :=
  let general : SimpPlan × PlanInfo :=
    let len := sig.length
    let init := collectLocal nl len ik.jumps
    let adj := buildAdj nl len nl bis
    let reach := reachFixpoint forwardReachStep adj (len + 1) init
    let (keep, keptIdxs) := buildKeepInfo nl reach 0 bis
    let filterCase : SimpPlan × PlanInfo :=
      let (jumps, sumSz, ch) :=
        mergeKeptBlocks nl len keep bis (ik.jumps.eraseRange nl len) 0 ik.changed
      (.group (.filter keep) pbs pk, ⟨jumps, 1 + sumSz + ik.size, none, ch⟩)
    List.casesOn keptIdxs
      (.group .unwrap pbs pk, ⟨ik.jumps.eraseRange nl len, ik.size, ik.tailJump, true⟩)
      fun idx rest =>
        List.casesOn rest
          (Option.casesOn (getBlockInfo? idx bis) filterCase fun p =>
            let ts := p.1
            let ib := p.2
            let jId := nl + idx
            let kc := ik.jumps.get jId
            let selfRec := ib.jumps.get jId != 0
            let isTail := Option.casesOn ik.tailJump false fun t =>
              t.1 == jId && Ty.listBeq t.2 ts
            let jumps := (ik.jumps.eraseRange nl len).merge (ib.jumps.eraseRange nl len)
            if !selfRec && (isTail || kc == 1) then
              let tj := if isTail then ib.tailJump else none
              (.group (.splice idx) pbs pk, ⟨jumps, ik.size - 1 + ib.size, tj, true⟩)
            else
              let anyDrop := keep.any (!·)
              (.group (.filter keep) pbs pk,
                ⟨jumps, 1 + ib.size + ik.size, none, anyDrop || ib.changed || ik.changed⟩))
          fun _ _ => filterCase
  List.casesOn sig
    (List.casesOn bis (.group .unwrap pbs pk, ⟨ik.jumps, ik.size, ik.tailJump, true⟩)
      fun _ _ => general)
    fun ts sigRest =>
      List.casesOn sigRest
        (List.casesOn bis general fun p bisRest =>
          List.casesOn bisRest
            (let ib := p.2
             let kc := ik.jumps.get nl
             if kc == 0 then
               (.group .unwrap pbs pk, ⟨ik.jumps.eraseRange nl 1, ik.size, ik.tailJump, true⟩)
             else
               let selfRec := ib.jumps.get nl != 0
               let isTail := Option.casesOn ik.tailJump false fun t =>
                 t.1 == nl && Ty.listBeq t.2 ts
               let jumps := (ik.jumps.eraseRange nl 1).merge (ib.jumps.eraseRange nl 1)
               if !selfRec && (isTail || kc == 1) then
                 let tj := if isTail then ib.tailJump else none
                 (.group (.splice 0) pbs pk, ⟨jumps, ik.size - 1 + ib.size, tj, true⟩)
               else
                 (.group (.filter [true]) pbs pk,
                   ⟨jumps, 1 + ib.size + ik.size, none, ib.changed || ik.changed⟩))
            fun _ _ => general)
        fun _ _ => general

mutual
/-- Single-pass bottom-up planner over `TFlat rs` tracking enclosing label depth `nl`. -/
def buildPlan {rs : List Ty} (nl : Nat) (tf : TFlat rs) : SimpPlan × PlanInfo :=
  let mk1 (r : SimpPlan × PlanInfo) : SimpPlan × PlanInfo :=
    (.node1 r.1, ⟨r.2.jumps, 1 + r.2.size, none, r.2.changed⟩)
  let leaf : SimpPlan × PlanInfo := (.leaf, ⟨.empty, 1, none, false⟩)
  TFlat.casesOn (motive_1 := fun _ => SimpPlan × PlanInfo) tf
    (fun _ k => mk1 (buildPlan nl k))
    (fun _ k => mk1 (buildPlan nl k))
    (fun _ k => mk1 (buildPlan nl k))
    (fun _ _ k => mk1 (buildPlan nl k))
    (fun _ _ k => mk1 (buildPlan nl k))
    (fun _ _ _ _ k _ => mk1 (buildPlan nl k))
    (fun _ _ _ _ _ k => mk1 (buildPlan nl k))
    (fun _ _ _ _ k => mk1 (buildPlan nl k))
    (fun _ _ _ body k =>
      let rb := buildPlan 1 body
      let rk := buildPlan nl k
      (.node2 rb.1 rk.1,
        ⟨rk.2.jumps, 1 + rb.2.size + rk.2.size, none, rb.2.changed || rk.2.changed⟩))
    (fun _ t e =>
      let rt := buildPlan nl t
      let re := buildPlan nl e
      (.node2 rt.1 re.1,
        ⟨rt.2.jumps.merge re.2.jumps, 1 + rt.2.size + re.2.size, none,
          rt.2.changed || re.2.changed⟩))
    (fun {ts} j _ =>
      if j < nl then
        let lvl := nl - 1 - j
        (.leaf, ⟨JumpMap.singleton lvl, 1, some (lvl, ts), false⟩)
      else leaf)
    (fun _ => leaf)
    (fun _ _ _ => leaf)
    leaf
    (fun {sig} bodies k =>
      let nl' := nl + sig.length
      let rbs := buildPlanB nl' bodies
      let rk := buildPlan nl' k
      decideGroup nl sig rbs.1 rbs.2 rk.1 rk.2)
termination_by structural tf

/-- Block-list companion of `buildPlan`. -/
def buildPlanB {rs : List Ty} (nl : Nat) {sig : List (List Ty)} (tb : TBlocks rs sig) :
    SimpPlanB × List (List Ty × PlanInfo) :=
  TBlocks.casesOn (motive_2 := fun _ _ => SimpPlanB × List (List Ty × PlanInfo)) tb (.nil, [])
    fun {ts} {_} b bs =>
      let rb := buildPlan nl b
      let rbs := buildPlanB nl bs
      (.cons rb.1 rbs.1, (ts, rb.2) :: rbs.2)
termination_by structural tb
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
def allFalse (sig : List (List Ty)) : Tup BoolL sig :=
  List.casesOn (motive := fun s => Tup BoolL s) sig () fun _ sig' => (false, allFalse sig')

/-- Tuple with `true` at position `idx` and `false` elsewhere. -/
def oneTrue (idx : Nat) (sig : List (List Ty)) : Tup BoolL sig :=
  List.casesOn (motive := fun s => Tup BoolL s) sig () fun _ sig' =>
    Nat.casesOn idx (true, allFalse sig') fun idx' => (false, oneTrue idx' sig')

/-- Convert a boolean mask into a `Tup BoolL sig` (padding short masks with `false`). -/
def boolTup (ks : List Bool) (sig : List (List Ty)) : Tup BoolL sig :=
  List.casesOn (motive := fun s => Tup BoolL s) sig () fun _ sig' =>
    List.casesOn ks (false, allFalse sig') fun k ks' => (k, boolTup ks' sig')

/-- Tuple of `.dead` labels matching `sig`. -/
def deadTup {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sig : List (List Ty)) : Tup (PlanL V L rs) sig :=
  List.casesOn (motive := fun s => Tup (PlanL V L rs) s) sig () fun _ sig' =>
    (.dead, deadTup sig')

/-- Filter a group signature `sig` by boolean mask `ks`. -/
def filterSig (ks : List Bool) (sig : List (List Ty)) : List (List Ty) :=
  match sig with
  | [] => []
  | ts :: sig' =>
    List.casesOn ks [] fun k ks' => Bool.casesOn k (filterSig ks' sig') (ts :: filterSig ks' sig')
termination_by structural sig

/-- Expand kept output labels `Tup L (filterSig ks sig)` to `Tup (PlanL V L rs) sig`. -/
def expandKeepLabels {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ks : List Bool) (sig : List (List Ty)) :
    Tup L (filterSig ks sig) → Tup (PlanL V L rs) sig :=
  List.casesOn
    (motive := fun s => Tup L (filterSig ks s) → Tup (PlanL V L rs) s) sig
    (fun _ => ())
    (fun _ sig' =>
      List.casesOn
        (motive := fun k => Tup L (filterSig k (_ :: sig')) → Tup (PlanL V L rs) (_ :: sig')) ks
        (fun _ => (.dead, deadTup sig'))
        (fun b ks' =>
          Bool.casesOn
            (motive := fun b =>
              Tup L (filterSig (b :: ks') (_ :: sig')) → Tup (PlanL V L rs) (_ :: sig')) b
            (fun js => (.dead, expandKeepLabels ks' sig' js))
            (fun js => (.keep js.1, expandKeepLabels ks' sig' js.2))))

/-! ## Canonical first-order `TFlat` validator & rewriter (`validatePlanFlat`, `rewriteExprFlat`) -/

/-- Insert a type-tagged tuple into a de Bruijn level `Trie` environment. -/
def sgpInsertTup {α : Type} {W : α → Type} (depth : Nat) (env : Trie ((a : α) × W a))
    {ts : List α} : Tup W ts → Trie ((a : α) × W a) :=
  List.casesOn (motive := fun s => Tup W s → Trie ((a : α) × W a)) ts
    (fun _ => env)
    (fun a _ ws => sgpInsertTup (depth + 1) (env.insert depth ⟨a, ws.1⟩) ws.2)

/-- Initialize a `Trie` environment for parameter types `as`. -/
def sgpInitEnv {W : Ty → Type} (fresh : ∀ {t : Ty}, K t → Nat → W t) (as : List Ty) :
    Trie ((t : Ty) × W t) :=
  sgpInsertTup 0 .empty (tupFreshWith fresh as (Tup.levels as 0) 0)

/-- Resolve an input operand `Arg K t` in a level-indexed variable `Trie`. -/
def sgpResolveArg (depth : Nat) (env : Trie ((t : Ty) × Arg K t))
    {t : Ty} (a : Arg K t) : Arg (Arg K) t :=
  Arg.casesOn a
    (fun idx =>
      Option.casesOn (env.find? (depth - 1 - idx)) (.imm default) fun p =>
        Option.casesOn (castTy p.1 t p.2) (.imm default) Arg.var)
    Arg.imm

/-- Tuple companion of `sgpResolveArg`. -/
def sgpResolveArgs (depth : Nat) (env : Trie ((t : Ty) × Arg K t))
    {ts : List Ty} : Tup (Arg K) ts → Tup (Arg (Arg K)) ts :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Tup (Arg (Arg K)) s) ts
    (fun _ => ())
    (fun _ _ xs => (sgpResolveArg depth env xs.1, sgpResolveArgs depth env xs.2))

/-- Resolve a `BoolL` flag in a level-indexed label `Trie`. -/
def sgpResolveBoolL (depth : Nat) (env : Trie ((ts : List Ty) × BoolL ts))
    (ts : List Ty) (j : Nat) : Bool :=
  Option.casesOn (env.find? (depth - 1 - j)) false fun p =>
    match listTyDecEq p.1 ts with
    | isTrue _ => p.2
    | isFalse _ => false

/-- First-order `PlanL` payload matching PHOAS `PlanL`. -/
inductive PlanLFlat (rs : List Ty) : List Ty → Type
  | keep {ts : List Ty} (outLbl : Nat) : PlanLFlat rs ts
  | dead {ts : List Ty} : PlanLFlat rs ts
  | splice {ts : List Ty} (body : Nat → Nat → Tup (Arg K) ts → TFlat rs) : PlanLFlat rs ts

/-- Resolve a `PlanLFlat` entry in a level-indexed label `Trie`. -/
def sgpResolvePlanL {rs : List Ty} (depth : Nat) (env : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (ts : List Ty) (j : Nat) : PlanLFlat rs ts :=
  Option.casesOn (env.find? (depth - 1 - j)) .dead fun p =>
    match listTyDecEq p.1 ts with
    | isTrue eq => eq ▸ p.2
    | isFalse _ => .dead

/-- Tuple of `.dead` `PlanLFlat` labels matching `sig`. -/
def deadTupFlat {rs : List Ty} (sig : List (List Ty)) : Tup (PlanLFlat rs) sig :=
  List.casesOn (motive := fun s => Tup (PlanLFlat rs) s) sig () fun _ sig' =>
    (.dead, deadTupFlat sig')

/-- Expand kept output label levels `Tup KL (filterSig ks sig)` to `Tup (PlanLFlat rs)`. -/
def expandKeepFlat {rs : List Ty} (ks : List Bool) (sig : List (List Ty)) :
    Tup KL (filterSig ks sig) → Tup (PlanLFlat rs) sig :=
  List.casesOn
    (motive := fun s => Tup KL (filterSig ks s) → Tup (PlanLFlat rs) s) sig
    (fun _ => ())
    (fun _ sig' =>
      List.casesOn
        (motive := fun k => Tup KL (filterSig k (_ :: sig')) → Tup (PlanLFlat rs) (_ :: sig')) ks
        (fun _ => (.dead, deadTupFlat sig'))
        (fun b ks' =>
          Bool.casesOn
            (motive := fun b =>
              Tup KL (filterSig (b :: ks') (_ :: sig')) → Tup (PlanLFlat rs) (_ :: sig')) b
            (fun js => (.dead, expandKeepFlat ks' sig' js))
            (fun js => (.keep js.1, expandKeepFlat ks' sig' js.2))))

/-- Fallback `.hlt` `TBlocks` for structural plan-mismatch cases. -/
def mkHltTBlocks {rs : List Ty} (sig : List (List Ty)) : TBlocks rs sig :=
  List.casesOn (motive := fun s => TBlocks rs s) sig .nil fun _ sig' =>
    .cons .hlt (mkHltTBlocks sig')

mutual
/-- Single-pass `O(N)` validator checking plan structure and verifying no reachable `.jump`
targets a dropped (`.dead`) label directly on `TFlat`. -/
def validatePlanFlat {rs : List Ty} (plan : SimpPlan)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts)) (tf : TFlat rs) : Bool :=
  let fl : ∀ {ts : List Ty}, Op K ts → TFlat rs → Bool := fun _ _ => false
  let fs : Sym → TFlat rs → Bool := fun _ _ => false
  let fld : Ty → Arg K i64 → TFlat rs → Bool := fun _ _ _ => false
  let fst : ∀ {t : Ty}, Arg K t → Arg K i64 → TFlat rs → Bool := fun _ _ _ => false
  let fc : Sym → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → InlineHint → Bool :=
    fun _ _ _ _ _ _ => false
  let fct : CallTable → ∀ {as : List Ty}, List Ty → Arg K i32 → Tup (Arg K) as → TFlat rs → Bool :=
    fun _ _ _ _ _ _ => false
  let fci : Arg K i64 → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → Bool :=
    fun _ _ _ _ _ => false
  let fsa : Nat → Nat → List Ty → TFlat rs → TFlat rs → Bool := fun _ _ _ _ _ => false
  let fjz : Arg K .bool → TFlat rs → TFlat rs → Bool := fun _ _ _ => false
  let fjp : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → Bool := fun _ _ => false
  let frt : Tup (Arg K) rs → Bool := fun _ => false
  let fex : Sym → ∀ {as : List Ty}, Tup (Arg K) as → Bool := fun _ _ _ => false
  let fgr : ∀ {sig : List (List Ty)}, TBlocks rs sig → TFlat rs → Bool := fun _ _ => false
  SimpPlan.casesOn (motive_1 := fun _ => Bool) plan
    (TFlat.casesOn (motive_1 := fun _ => Bool) tf
      fl fs fs fld fst fc fct fci fsa fjz
      (fun {ts} j _ => sgpResolveBoolL inLD inLE ts j)
      (fun _ => true) (fun _ _ _ => true) true fgr)
    (fun pk =>
      let go (k : TFlat rs) : Bool := validatePlanFlat pk inLD inLE k
      TFlat.casesOn (motive_1 := fun _ => Bool) tf
        (fun _ k => go k) (fun _ k => go k) (fun _ k => go k) (fun _ _ k => go k)
        (fun _ _ k => go k) (fun _ _ _ _ k _ => go k) (fun _ _ _ _ _ k => go k)
        (fun _ _ _ _ k => go k) fsa fjz fjp frt fex false fgr)
    (fun pt pe =>
      TFlat.casesOn (motive_1 := fun _ => Bool) tf
        fl fs fs fld fst fc fct fci
        (fun _ _ ts body k =>
          validatePlanFlat pt 1 (Trie.empty.insert 0 ⟨ts, true⟩) body &&
          validatePlanFlat pe inLD inLE k)
        (fun _ t e => validatePlanFlat pt inLD inLE t && validatePlanFlat pe inLD inLE e)
        fjp frt fex false fgr)
    (fun act pbs pk =>
      TFlat.casesOn (motive_1 := fun _ => Bool) tf
        fl fs fs fld fst fc fct fci fsa fjz fjp frt fex false
        (fun {sig} bodies k =>
          let inLD' := inLD + sig.length
          GroupAct.casesOn (motive := fun _ => Bool) act
            (validatePlanFlat pk inLD' (sgpInsertTup inLD inLE (allFalse sig)) k)
            (fun idx =>
              let inLED := sgpInsertTup inLD inLE (allFalse sig)
              validateSpliceBlockFlat idx pbs inLD' inLED bodies &&
              validatePlanFlat pk inLD' (sgpInsertTup inLD inLE (oneTrue idx sig)) k)
            (fun keep =>
              let inLE' := sgpInsertTup inLD inLE (boolTup keep sig)
              validateFilteredBlocksFlat keep pbs inLD' inLE' bodies &&
              validatePlanFlat pk inLD' inLE' k)))
termination_by structural plan

/-- Validate the single spliced block at index `idx` directly on `TBlocks`. -/
def validateSpliceBlockFlat {rs : List Ty} (idx : Nat) (pbs : SimpPlanB)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts))
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool :=
  SimpPlanB.casesOn (motive_2 := fun _ => Bool) pbs false fun pb pbs' =>
    TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb false fun b bs =>
      Nat.casesOn idx
        (validatePlanFlat pb inLD inLE b)
        (fun idx' => validateSpliceBlockFlat idx' pbs' inLD inLE bs)
termination_by structural pbs

/-- Validate every kept block in a `.filter keep` group directly on `TBlocks`. -/
def validateFilteredBlocksFlat {rs : List Ty} (ks : List Bool) (pbs : SimpPlanB)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts))
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool :=
  SimpPlanB.casesOn (motive_2 := fun _ => Bool) pbs
    (TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb
      (List.casesOn ks true fun _ _ => false) fun _ _ => false)
    (fun pb pbs' =>
      TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb false fun b bs =>
        List.casesOn ks false fun k ks' =>
          Bool.casesOn k
            (validateFilteredBlocksFlat ks' pbs' inLD inLE bs)
            (validatePlanFlat pb inLD inLE b &&
              validateFilteredBlocksFlat ks' pbs' inLD inLE bs))
termination_by structural pbs
end

mutual
/-- Single-pass structural `TFlat` rewriter guided by `SimpPlan` using `PlanLFlat` output-depth
closures (`0` shifts, `termination_by structural`). -/
def rewriteExprFlat {rs : List Ty} (plan : SimpPlan)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (outVD outLD : Nat) (tf : TFlat rs) : TFlat rs :=
  let hl : ∀ {ts : List Ty}, Op K ts → TFlat rs → TFlat rs := fun _ _ => .hlt
  let hs : Sym → TFlat rs → TFlat rs := fun _ _ => .hlt
  let hld : Ty → Arg K i64 → TFlat rs → TFlat rs := fun _ _ _ => .hlt
  let hst : ∀ {t : Ty}, Arg K t → Arg K i64 → TFlat rs → TFlat rs := fun _ _ _ => .hlt
  let hc : Sym → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → InlineHint → TFlat rs :=
    fun _ _ _ _ _ _ => .hlt
  let hct : CallTable → ∀ {as : List Ty}, List Ty → Arg K i32 → Tup (Arg K) as → TFlat rs →
      TFlat rs := fun _ _ _ _ _ _ => .hlt
  let hci : Arg K i64 → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → TFlat rs :=
    fun _ _ _ _ _ => .hlt
  let hsa : Nat → Nat → List Ty → TFlat rs → TFlat rs → TFlat rs := fun _ _ _ _ _ => .hlt
  let hjz : Arg K .bool → TFlat rs → TFlat rs → TFlat rs := fun _ _ _ => .hlt
  let hjp : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → TFlat rs := fun _ _ => .hlt
  let hrt : Tup (Arg K) rs → TFlat rs := fun _ => .hlt
  let hex : Sym → ∀ {as : List Ty}, Tup (Arg K) as → TFlat rs := fun _ _ _ => .hlt
  let hgr : ∀ {sig : List (List Ty)}, TBlocks rs sig → TFlat rs → TFlat rs := fun _ _ => .hlt
  let mapA {t : Ty} (a : Arg K t) : Arg K t := idxArg outVD (flattenArg (sgpResolveArg inVD inVE a))
  let mapAs {ts : List Ty} (xs : Tup (Arg K) ts) : Tup (Arg K) ts :=
    idxArgs outVD (flattenArgs (sgpResolveArgs inVD inVE xs))
  SimpPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
    (TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
      hl hs hs hld hst hc hct hci hsa hjz
      (fun {ts} j args =>
        let args' := flattenArgs (sgpResolveArgs inVD inVE args)
        PlanLFlat.casesOn (motive := fun _ => TFlat rs) (sgpResolvePlanL inLD inLE ts j)
          (fun outLbl => .jump (outLD - 1 - outLbl) (idxArgs outVD args'))
          .hlt
          (fun body => body outVD outLD args'))
      (fun vs => .ret (mapAs vs))
      (fun f _ args => .exit f (mapAs args))
      .hlt hgr)
    (fun pk =>
      let goTs (ts : List Ty) (k : TFlat rs) : TFlat rs :=
        rewriteExprFlat pk (inVD + ts.length)
          (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
          inLD inLE (outVD + ts.length) outLD k
      let go1 (t : Ty) (k : TFlat rs) : TFlat rs :=
        rewriteExprFlat pk (inVD + 1)
          (sgpInsertTup (ts := [t]) inVD inVE (.var outVD, ()))
          inLD inLE (outVD + 1) outLD k
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {ts} op k => .let_ ⟨op.code, mapAs op.args⟩ (goTs ts k))
        (fun sym k => .roAddr sym (go1 i64 k))
        (fun sym k => .fnAddr sym (go1 i64 k))
        (fun t a k => .load t (mapA a) (go1 t k))
        (fun v a k =>
          .store (mapA v) (mapA a) (rewriteExprFlat pk inVD inVE inLD inLE outVD outLD k))
        (fun f _ bs args k h => .call f bs (hint := h) (mapAs args) (goTs bs k))
        (fun tbl _ bs idx args k => .callTable tbl bs (mapA idx) (mapAs args) (goTs bs k))
        (fun fn _ bs args k => .callInd (mapA fn) bs (mapAs args) (goTs bs k))
        hsa hjz hjp hrt hex .hlt hgr)
    (fun pt pe =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        hl hs hs hld hst hc hct hci
        (fun size align ts body k =>
          .stackalloc size align ts
            (rewriteExprFlat pt (inVD + 1)
              (sgpInsertTup (ts := [i64]) inVD inVE (.var outVD, ()))
              1 (Trie.empty.insert 0 ⟨ts, .keep 0⟩) (outVD + 1) 1 body)
            (rewriteExprFlat pe (inVD + ts.length)
              (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
              inLD inLE (outVD + ts.length) outLD k))
        (fun c t e =>
          .jnz (mapA c)
            (rewriteExprFlat pt inVD inVE inLD inLE outVD outLD t)
            (rewriteExprFlat pe inVD inVE inLD inLE outVD outLD e))
        hjp hrt hex .hlt hgr)
    (fun act pbs pk =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        hl hs hs hld hst hc hct hci hsa hjz hjp hrt hex .hlt
        (fun {sig} bodies k =>
          let inLD' := inLD + sig.length
          GroupAct.casesOn (motive := fun _ => TFlat rs) act
            (rewriteExprFlat pk inVD inVE inLD'
              (sgpInsertTup inLD inLE (deadTupFlat sig)) outVD outLD k)
            (fun idx =>
              let inLEDead := sgpInsertTup inLD inLE (deadTupFlat sig)
              let ls := rewriteSpliceLabelsFlat idx pbs inVD inVE inLD' inLEDead bodies
              rewriteExprFlat pk inVD inVE inLD' (sgpInsertTup inLD inLE ls) outVD outLD k)
            (fun keep =>
              let keptSig := filterSig keep sig
              let ls := expandKeepFlat keep sig (Tup.levels keptSig outLD)
              let inLE' := sgpInsertTup inLD inLE ls
              let outLD' := outLD + keptSig.length
              .group (sig := keptSig)
                (rewriteFilteredBlocksFlat keep pbs inVD inVE inLD' inLE' outVD outLD' bodies)
                (rewriteExprFlat pk inVD inVE inLD' inLE' outVD outLD' k))))
termination_by structural plan

/-- Build `Tup (PlanLFlat rs) sig` assigning `.splice` to block `idx` and `.dead` elsewhere. -/
def rewriteSpliceLabelsFlat {rs : List Ty} (idx : Nat) (pbs : SimpPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Tup (PlanLFlat rs) sig :=
  TBlocks.casesOn (motive_2 := fun s _ => Tup (PlanLFlat rs) s) tb () fun {ts} {sig'} b bs =>
    SimpPlanB.casesOn (motive_2 := fun _ => Tup (PlanLFlat rs) (ts :: sig')) pbs
      (.dead, deadTupFlat sig')
      fun pb pbs' =>
        Nat.casesOn idx
          (.splice fun ovd old args =>
            rewriteExprFlat pb (inVD + ts.length) (sgpInsertTup inVD inVE args) inLD inLE ovd old b,
           deadTupFlat sig')
          (fun idx' => (.dead, rewriteSpliceLabelsFlat idx' pbs' inVD inVE inLD inLE bs))
termination_by structural pbs

/-- Rewrite only kept blocks matching `true` in `ks` directly on `TBlocks`. -/
def rewriteFilteredBlocksFlat {rs : List Ty} (ks : List Bool) (pbs : SimpPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (outVD outLD : Nat) {sig : List (List Ty)} (tb : TBlocks rs sig) :
    TBlocks rs (filterSig ks sig) :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs (filterSig ks s)) tb .nil
    fun {ts} {sig'} b bs =>
      List.casesOn (motive := fun k => TBlocks rs (filterSig k (ts :: sig'))) ks .nil fun k ks' =>
        Bool.casesOn (motive := fun k => TBlocks rs (filterSig (k :: ks') (ts :: sig'))) k
          (SimpPlanB.casesOn (motive_2 := fun _ => TBlocks rs (filterSig ks' sig')) pbs
            (mkHltTBlocks (filterSig ks' sig'))
            fun _ pbs' =>
              rewriteFilteredBlocksFlat ks' pbs' inVD inVE inLD inLE outVD outLD bs)
          (SimpPlanB.casesOn (motive_2 := fun _ => TBlocks rs (ts :: filterSig ks' sig')) pbs
            (.cons .hlt (mkHltTBlocks (filterSig ks' sig')))
            fun pb pbs' =>
              .cons
                (rewriteExprFlat pb (inVD + ts.length)
                  (sgpInsertTup inVD inVE (toArgTup (Tup.levels ts outVD)))
                  inLD inLE (outVD + ts.length) outLD b)
                (rewriteFilteredBlocksFlat ks' pbs' inVD inVE inLD inLE outVD outLD bs))
termination_by structural pbs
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
