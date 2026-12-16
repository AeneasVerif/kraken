module

public import LeanQbe.T.CondThreadOptBase

/-!
# Cross-Block Dominating-Guard CSE & Guard-Head Threading (`LeanQbe.T.CondThreadOptCross`)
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

/-! ## Part 1b: Cross-Block Dominating-Guard CSE & Guard-Head Threading (`Func.pathCondOpt`) -/

namespace CondThreadOpt

open OptFlatPlanKit

/-- Check whether `TFlat` contains any `.group` node. -/
def tflatHasGroup {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ k => tflatHasGroup k) (fun _ k => tflatHasGroup k) (fun _ k => tflatHasGroup k)
    (fun _ _ k => tflatHasGroup k) (fun _ _ k => tflatHasGroup k)
    (fun _ _ _ _ k _ => tflatHasGroup k) (fun _ _ _ _ _ k => tflatHasGroup k)
    (fun _ _ _ _ k => tflatHasGroup k) (fun _ _ _ b k => tflatHasGroup b || tflatHasGroup k)
    (fun _ t e => tflatHasGroup t || tflatHasGroup e)
    (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false (fun _ _ => true)
termination_by structural tf

/-- Kernel-reducible syntactic equality on `BoolFact`. -/
def boolFactEq (f1 f2 : BoolFact) : Bool :=
  BoolFact.casesOn f1
    (fun i1 b1 =>
      BoolFact.casesOn f2 (fun i2 b2 => i1 == i2 && b1 == b2)
        (fun _ _ _ _ => false) (fun _ _ _ => false))
    (fun o1 w1 l1 r1 =>
      BoolFact.casesOn f2 (fun _ _ => false)
        (fun o2 w2 l2 r2 =>
          if h : w1 = w2 then o1 == o2 && symBitsBeq (h ▸ l1) l2 && symBitsBeq (h ▸ r1) r2
          else false)
        (fun _ _ _ => false))
    (fun o1 l1 r1 =>
      BoolFact.casesOn f2 (fun _ _ => false) (fun _ _ _ _ => false)
        (fun o2 l2 r2 => o1 == o2 && fKeyBeq l1 l2 && fKeyBeq r1 r2))

/-- True iff symbolic `FKey` only references lexical variables `< bound`. -/
def fKeyScoped (bound : Nat) {t : Ty} (k : FKey t) : Bool :=
  Arg.casesOn k (fun i => i < bound) fun _ => true

/-- True iff `SymBits` only references lexical variables `< bound`. -/
def symBitsScoped (bound : Nat) {w : Nat} (s : SymBits w) : Bool :=
  SymBits.casesOn s (fun k => fKeyScoped bound k) fun _ _ _ _ src => fKeyScoped bound src

/-- True iff `BoolFact` only references lexical variables `< bound`. -/
def boolFactScoped (bound : Nat) (f : BoolFact) : Bool :=
  BoolFact.casesOn f (fun i _ => i < bound)
    (fun _ _ l r => symBitsScoped bound l && symBitsScoped bound r)
    (fun _ l r => fKeyScoped bound l && fKeyScoped bound r)

/-- True iff each block's required facts are scoped to outer variables `< baseD` plus that
block's own parameter IDs `[baseD, baseD + ts.length)`. -/
def blkFactsScoped (baseD : Nat) (sig : List (List Ty)) (bfs : List (List BoolFact)) : Bool :=
  List.casesOn sig
    (List.casesOn bfs true fun _ _ => false)
    fun ts sig' =>
      List.casesOn bfs false fun fs bfs' =>
        fs.all (boolFactScoped (baseD + ts.length)) && blkFactsScoped baseD sig' bfs'
termination_by structural sig

/-- Evaluate a constant `SymBits w` containing no variable references. -/
def symBitsConst? {w : Nat} (s : SymBits w) : Option (BitVec w) :=
  SymBits.casesOn s
    (fun k => Arg.casesOn k (fun _ => none) some)
    (fun kind _ w' _ src =>
      Arg.casesOn src (fun _ => none) fun c =>
        ExtKind.casesOn kind (some (c.setWidth w')) (some (c.signExtend w')))

set_option backward.match.sparseCases true in
/-- Check whether one fact `f` implies `.cmpBits o w l r` (and both sides are in scope/defined). -/
def singleFactImpliesCmpBits (f : BoolFact) (o : CmpOp) (w : Nat) (l r : SymBits w) : Bool :=
  BoolFact.casesOn f (fun _ _ => false)
    (fun o₁ w₁ x₁ y₁ =>
      if h : w₁ = w then
        let x₁' := h ▸ x₁
        let y₁' := h ▸ y₁
        match factImpliesCmpBits o₁ x₁' y₁' o l r with
        | some true => true
        | _ =>
          match y₁', r with
          | .fkey (.imm c₁), .fkey (.imm c₂) =>
            symBitsBeq l x₁' && cmpConstImplies o₁ c₁ o c₂ == some true
          | _, _ => false
      else false)
    (fun _ _ _ => false)

/-- Check whether `facts` semantically implies `.cmpBits o w l r` with in-scope defined operands. -/
def cmpBitsImplied (facts : List BoolFact) (o : CmpOp) (w : Nat) (l r : SymBits w) : Bool :=
  Option.casesOn (symBitsConst? l)
    (Option.casesOn (symBitsConst? r)
      (facts.any fun f => singleFactImpliesCmpBits f o w l r)
      fun cr => facts.any fun f => singleFactImpliesCmpBits f o w l (.fkey (.imm cr)))
    fun cl =>
      Option.casesOn (symBitsConst? r)
        (facts.any fun f => singleFactImpliesCmpBits f o.swap w r (.fkey (.imm cl)))
        fun cr => CmpOp.evalBits o cl cr

/-- Resolve a `.bool` `FKey` to a known constant under `facts`. -/
def fKeyBoolVal? (facts : List BoolFact) (k : FKey .bool) : Option Bool :=
  Arg.casesOn k (lookupVarFact facts) some

/-- Check whether `facts` semantically implies `.cmpBool o l r` with in-scope defined operands. -/
def cmpBoolImplied (facts : List BoolFact) (o : CmpOp) (l r : FKey .bool) : Bool :=
  Option.casesOn (fKeyBoolVal? facts l) (queryCmpBool facts o l r == some true) fun vl =>
    Option.casesOn (fKeyBoolVal? facts r) (queryCmpBool facts o l r == some true) fun vr =>
      CmpOp.evalBool o vl vr

/-- Check whether `facts` semantically implies `f` (preserving `BoolFact.Holds`). -/
def factImplied (facts : List BoolFact) (f : BoolFact) : Bool :=
  BoolFact.casesOn f
    (fun i c => lookupVarFact facts i == some c)
    (fun o w l r => cmpBitsImplied facts o w l r)
    (fun o l r => cmpBoolImplied facts o l r)

/-- Weakest common comparison implied by `o₁ ∨ o₂` on the same `(lhs, rhs)` pair. -/
def joinCmpOp (o₁ o₂ : CmpOp) : Option CmpOp :=
  CmpOp.casesOn o₁
    (CmpOp.casesOn o₂ none none (some .ule) none (some .uge) none (some .sle) none (some .sge) none)
    none
    (CmpOp.casesOn o₂ (some .ule) none none none (some .ne) none none none none none)
    none
    (CmpOp.casesOn o₂ (some .uge) none (some .ne) none none none none none none none)
    none
    (CmpOp.casesOn o₂ (some .sle) none none none none none none none (some .ne) none)
    none
    (CmpOp.casesOn o₂ (some .sge) none none none none none (some .ne) none none none)
    none

/-- Join two constant-RHS bitvector comparisons on the same symbolic operand `x` (e.g.
`x == -1` ∨ `x == 1` ↦ `x ≠ 0`, `x == -1` ∨ `x == 0` ↦ `x ≤s 0`, `x == 0` ∨ `x == 1` ↦ `x ≥s 0`
and `x ≤u 1`), keeping only candidate facts implied by `cmpConstImplies` on both sides. -/
def joinConstCmpFacts {w : Nat} (x : SymBits w) (o₁ : CmpOp) (c₁ : BitVec w)
    (o₂ : CmpOp) (c₂ : BitVec w) : List BoolFact :=
  let cMaxS := if c₁.toInt ≥ c₂.toInt then c₁ else c₂
  let cMinS := if c₁.toInt ≤ c₂.toInt then c₁ else c₂
  let cMaxU := if c₁.toNat ≥ c₂.toNat then c₁ else c₂
  let cMinU := if c₁.toNat ≤ c₂.toNat then c₁ else c₂
  let cands : List (CmpOp × BitVec w) :=
    [(.ne, 0#w)] ++
    (if 0 < w && cMaxS != bvIntMax w then [(.sle, cMaxS)] else []) ++
    (if 0 < w && cMinS != BitVec.intMin w then [(.sge, cMinS)] else []) ++
    (if cMaxU != BitVec.allOnes w then [(.ule, cMaxU)] else []) ++
    (if cMinU != 0#w then [(.uge, cMinU)] else [])
  cands.filterMap fun (oc, cc) =>
    if cmpConstImplies o₁ c₁ oc cc == some true &&
        cmpConstImplies o₂ c₂ oc cc == some true then
      some (.cmpBits oc w x (.fkey (.imm cc)))
    else none

/-- Join two bitvector comparison facts on matching (or swapped) operands via `joinCmpOp` or
distinct-constant range/non-zero joins via `joinConstCmpFacts`. -/
def joinCmpFacts (f₁ f₂ : BoolFact) : List BoolFact :=
  BoolFact.casesOn f₁ (fun _ _ => [])
    (fun o₁ w₁ l₁ r₁ =>
      BoolFact.casesOn f₂ (fun _ _ => [])
        (fun o₂ w₂ l₂ r₂ =>
          if h : w₁ = w₂ then
            let l₁' := h ▸ l₁
            let r₁' := h ▸ r₁
            if symBitsBeq l₁' l₂ && symBitsBeq r₁' r₂ then
              ((joinCmpOp o₁ o₂).map fun oj => .cmpBits oj w₂ l₂ r₂).toList
            else if symBitsBeq l₁' r₂ && symBitsBeq r₁' l₂ then
              ((joinCmpOp o₁ o₂.swap).map fun oj => .cmpBits oj w₂ l₁' r₁').toList
            else if symBitsBeq l₁' l₂ then
              SymBits.casesOn (motive := fun w' _ => SymBits w' → SymBits w' → List BoolFact) r₁'
                (fun k₁ l₂' r₂' => Arg.casesOn k₁ (fun _ => []) fun c₁ =>
                  SymBits.casesOn (motive := fun w'' _ => BitVec w'' → SymBits w'' → List BoolFact)
                    r₂'
                    (fun k₂ c₁' l₂'' => Arg.casesOn k₂ (fun _ => []) fun c₂ =>
                      joinConstCmpFacts l₂'' o₁ c₁' o₂ c₂)
                    (fun _ _ _ _ _ _ _ => []) c₁ l₂')
                (fun _ _ _ _ _ _ _ => []) l₂ r₂
            else []
          else [])
        (fun _ _ _ => []))
    (fun _ _ _ => [])

/-- Deduplicate a `BoolFact` list by `boolFactEq`, preserving first occurrence order. -/
def dedupFactsAux (acc fs : List BoolFact) : List BoolFact :=
  List.casesOn fs acc.reverse fun f rest =>
    if acc.any (boolFactEq f) then dedupFactsAux acc rest
    else dedupFactsAux (f :: acc) rest
termination_by structural fs

/-- Deduplicate a `BoolFact` list by `boolFactEq`. -/
def dedupFacts (fs : List BoolFact) : List BoolFact :=
  dedupFactsAux [] fs

/-- Semantic intersection of two `BoolFact` lists: retains facts from either side implied by the
other (e.g. `a < b` ∧ `a ≤ b` ↦ `a ≤ b`, `a < b` ∧ `b > a` ↦ `a < b`) plus 2-way comparison and
constant-range joins (e.g. `a < b` ∨ `a == b` ↦ `a ≤ b`, `x == -1` ∨ `x == 1` ↦ `x ≠ 0`). -/
def intersectFacts (a b : List BoolFact) : List BoolFact :=
  let fromA := a.filter (factImplied b)
  let fromB := b.filter (factImplied a)
  let joined := a.flatMap fun fa => b.flatMap fun fb => joinCmpFacts fa fb
  (dedupFacts (fromA ++ fromB ++ joined)).take 48

/-- True iff every fact in `sub` appears in `sup` (by `boolFactEq`). -/
def factsSubset (sub sup : List BoolFact) : Bool :=
  sub.all fun f => sup.any (boolFactEq f)

/-- Positional projection of an operand tuple `Tup (Arg (PVal V)) ts`. -/
def getPArgAt {V : Ty → Type} {ts : List Ty} :
    Tup (Arg (PVal V)) ts → Nat → Option ((t : Ty) × Arg (PVal V) t) :=
  List.casesOn (motive := fun s => Tup (Arg (PVal V)) s → Nat → Option ((t : Ty) × Arg (PVal V) t))
    ts (fun _ _ => none) fun t _ xs n =>
      Nat.casesOn n (some ⟨t, xs.1⟩) fun m => getPArgAt xs.2 m
termination_by structural ts

/-- True iff `FKey` references a block parameter `≥ baseD`. -/
def isParamFKey (baseD : Nat) {t : Ty} (k : FKey t) : Bool :=
  Arg.casesOn k (fun i => !(i < baseD)) fun _ => false

/-- True iff `SymBits` references a block parameter `≥ baseD`. -/
def isParamSym (baseD : Nat) {w : Nat} (s : SymBits w) : Bool :=
  SymBits.casesOn s (fun k => isParamFKey baseD k) fun _ _ _ _ src => isParamFKey baseD src

/-- Substitute block-parameter IDs `≥ baseD` in `FKey t` using jump arguments `args`. -/
def substFKey {V : Ty → Type} (baseD : Nat) {ts : List Ty} (args : Tup (Arg (PVal V)) ts)
    {t : Ty} (k : FKey t) : Option (FKey t) :=
  Arg.casesOn k
    (fun i =>
      if i < baseD then some (.var i)
      else
        Option.casesOn (getPArgAt args (i - baseD)) none fun p =>
          match tyDecEq p.1 t with
          | isTrue h => pFKey (h ▸ p.2)
          | isFalse _ => none)
    fun c => some (.imm c)

/-- Substitute block-parameter IDs `≥ baseD` in `SymBits w` using jump arguments `args`. -/
def substSymBits {V : Ty → Type} (baseD : Nat) {ts : List Ty} (args : Tup (Arg (PVal V)) ts)
    {w : Nat} (s : SymBits w) : Option (SymBits w) :=
  SymBits.casesOn (motive := fun w' _ => Option (SymBits w')) s
    (fun {w'} k =>
      Arg.casesOn k
        (fun i =>
          if i < baseD then some (.fkey (.var i))
          else
            Option.casesOn (getPArgAt args (i - baseD)) none fun p =>
              Ty.casesOn (motive := fun u => Arg (PVal V) u → Option (SymBits w')) p.1
                (fun _ => none)
                (fun w'' a => if h : w'' = w' then symBits? (h ▸ a) else none)
                (fun _ _ => none) (fun _ _ _ => none) p.2)
        fun c => some (.fkey (.imm c)))
    (fun kind m w' hle src =>
      (substFKey baseD args src).map fun src' => .ext kind m w' hle src')

/-- Check whether block-entry fact `f` (scoped to `baseD + ts.length`) is implied at a `.jump`
site with caller `facts` and bool-resolved jump arguments `rargs`. -/
def factImpliedAtJump {V : Ty → Type} (baseD : Nat) (facts : List BoolFact)
    {ts : List Ty} (rargs : Tup (Arg (PVal V)) ts) (f : BoolFact) : Bool :=
  BoolFact.casesOn f
    (fun i c =>
      if i < baseD then lookupVarFact facts i == some c
      else
        Option.casesOn (getPArgAt rargs (i - baseD)) false fun p =>
          Ty.casesOn (motive := fun u => Arg (PVal V) u → Bool) p.1
            (fun a => resolveBool? facts a == some c)
            (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) p.2)
    (fun o w l r =>
      Option.casesOn (substSymBits baseD rargs l) false fun l' =>
        Option.casesOn (substSymBits baseD rargs r) false fun r' =>
          if o.isRefl && symBitsBeq l' r' && (isParamSym baseD l || isParamSym baseD r) then true
          else cmpBitsImplied facts o w l' r')
    (fun o l r =>
      Option.casesOn (substFKey baseD rargs l) false fun l' =>
        Option.casesOn (substFKey baseD rargs r) false fun r' =>
          if o.isRefl && fKeyBeq l' r' && (isParamFKey baseD l || isParamFKey baseD r) then true
          else cmpBoolImplied facts o l' r')

/-- Check whether every required block-entry fact in `reqFacts` is implied at a `.jump` site. -/
def factsImpliedAtJump {V : Ty → Type} (baseD : Nat) (facts : List BoolFact)
    {ts : List Ty} (rargs : Tup (Arg (PVal V)) ts) (reqFacts : List BoolFact) : Bool :=
  reqFacts.all (factImpliedAtJump baseD facts rargs)

/-- Unwrap an `Op (CTOptV V) ts` into `Op V ts` when all arguments are real. -/
def toRealOp? {V : Ty → Type} {ts : List Ty} (op : Op (CTOptV V) ts) : Option (Op V ts) :=
  (toRealArgs? op.args).map fun rargs => ⟨op.code, rargs⟩

/-- Lift real values `Tup V ts` to `Tup (CTOptV V) ts`. -/
def toOptTup {V : Ty → Type} {ts : List Ty} : Tup V ts → Tup (CTOptV V) ts :=
  List.casesOn (motive := fun s => Tup V s → Tup (CTOptV V) s) ts (fun _ => ()) fun _ _ xs =>
    (some xs.1, toOptTup xs.2)
termination_by structural ts

/-- Build unknown `none` placeholders of type `Tup (CTOptV V) ts`. -/
def noneOptTup {V : Ty → Type} (ts : List Ty) : Tup (CTOptV V) ts :=
  List.casesOn (motive := fun s => Tup (CTOptV V) s) ts () fun _ rest => (none, noneOptTup rest)
termination_by structural ts

/-- Convert `Arg (PVal V)` tuple to `PVal V` tuple via `toPVal`. -/
def toPVals {V : Ty → Type} {ts : List Ty} : Tup (Arg (PVal V)) ts → Tup (PVal V) ts :=
  List.casesOn (motive := fun s => Tup (Arg (PVal V)) s → Tup (PVal V) s) ts (fun _ => ())
    fun _ _ xs => (toPVal xs.1, toPVals xs.2)
termination_by structural ts

/-- Fresh `PVal (CTOptV V)` wrapper for bound variables `xs : Tup V ts`. -/
def freshOptPVals {V : Ty → Type} (ts : List Ty) (xs : Tup V ts) (next : Nat) :
    Tup (PVal (CTOptV V)) ts :=
  freshPVals ts (toOptTup xs) next

/-- Unwrap output `Arg (CTOptV V)` tuple via `pOut` into `Tup (Arg V) ts`. -/
def tupPOutReal? {V : Ty → Type} {ts : List Ty} :
    Tup (Arg (PVal (CTOptV V))) ts → Option (Tup (Arg V) ts) :=
  List.casesOn (motive := fun s => Tup (Arg (PVal (CTOptV V))) s → Option (Tup (Arg V) s)) ts
    (fun _ => some ()) fun _ _ xs => do
      let ra ← toRealArg? (pOut xs.1)
      let ras ← tupPOutReal? xs.2
      pure (ra, ras)
termination_by structural ts

/-! ### Oracle heuristics and `CrossPlan` construction (`TFlat`) -/

/-- Set entry `i` in `List (Option α)` without `Array` overhead. -/
def listSetOpt {α : Type} (i : Nat) (v : Option α) (xs : List (Option α)) : List (Option α) :=
  List.casesOn xs [] fun x rest =>
    Nat.casesOn i (v :: rest) fun i' => x :: listSetOpt i' v rest
termination_by structural xs

/-- Read entry `i` from a list with default `d`. -/
def listGetD {α : Type} (d : α) (i : Nat) (xs : List α) : α :=
  List.casesOn xs d fun x rest => Nat.casesOn i x fun i' => listGetD d i' rest
termination_by structural xs

/-- Elementwise intersection of per-block optional path-fact lists. -/
def mergeFactLists (xs ys : List (Option (List BoolFact))) : List (Option (List BoolFact)) :=
  List.casesOn xs ys fun a as =>
    List.casesOn ys (a :: as) fun b bs =>
      let m := Option.casesOn a b fun x =>
        Option.casesOn b (some x) fun y => some (intersectFacts x y)
      m :: mergeFactLists as bs
termination_by structural xs

/-- Count AST nodes if `tf` is a pure `.let_*` chain ending in `.jump` or `.ret`. -/
def pureArmCost? {rs : List Ty} (budget : Nat) (tf : TFlat rs) : Option Nat :=
  TFlat.casesOn (motive_1 := fun _ => Option Nat) tf
    (fun _ k => Nat.casesOn budget none fun b => (pureArmCost? b k).map (· + 1))
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ => if budget > 0 then some 1 else none)
    (fun _ => if budget > 0 then some 1 else none)
    (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Check whether `bs` consists purely of tiny `≤ 4`-node forwarder blocks. -/
def isTinyForwarderB {rs : List Ty} {sig : List (List Ty)} (bs : TBlocks rs sig) : Option Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Option Nat) bs (some 0) fun b rest =>
    Option.casesOn (pureArmCost? 4 b) none fun c1 =>
      Option.casesOn (isTinyForwarderB rest) none fun c2 => some (c1 + c2)
termination_by structural bs

/-- Heuristic check: `.group`-free resolved arm tail has `≤ emitRem` emitted pure nodes (counting
`.elim` and resolved `.jnz` steps as `0` emitted nodes, bounded by `fuel`). -/
def checkThreadableTail {rs : List Ty} (facts : List BoolFact) (inD : Nat)
    (inE : Trie ((t : Ty) × PVal K t)) (outD emitRem fuel : Nat) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      Nat.casesOn fuel false fun f =>
        let opW : Op (PVal K) ts :=
          ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
        PCStep.casesOn (pcStep opW facts outD)
          (fun res =>
            checkThreadableTail facts (inD + ts.length) (insertTupEnv inD inE res) outD emitRem f k)
          (fun _ wrap =>
            Nat.casesOn emitRem false fun e =>
              checkThreadableTail facts (inD + ts.length)
                (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) e f k))
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun _ t e =>
      Nat.casesOn fuel false fun f =>
        checkThreadableTail facts inD inE outD emitRem f t ||
        checkThreadableTail facts inD inE outD emitRem f e)
    (fun _ _ => emitRem > 0) (fun _ => emitRem > 0) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf

/-- Heuristic check: block head has `≤ budget` `.let_`/tiny `.group` nodes before `.jnz` with
at least one pure `≤ 3`-node arm or multi-way cascaded `.jnz` tail. -/
def checkThreadableHead {rs : List Ty} (facts : List BoolFact) (inD : Nat)
    (inE : Trie ((t : Ty) × PVal K t)) (outD budget : Nat) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      Nat.casesOn budget false fun b =>
        let opW : Op (PVal K) ts :=
          ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
        PCStep.casesOn (pcStep opW facts outD)
          (fun res =>
            checkThreadableHead facts (inD + ts.length) (insertTupEnv inD inE res) outD b k)
          (fun _ wrap =>
            checkThreadableHead facts (inD + ts.length)
              (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) b k))
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun _ t e =>
      checkThreadableTail facts inD inE outD 3 budget t ||
      checkThreadableTail facts inD inE outD 3 budget e)
    (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
    (fun bs k =>
      Option.casesOn (isTinyForwarderB bs) false fun gc =>
        gc ≤ 4 && budget > gc && checkThreadableHead facts inD inE outD (budget - gc) k)
termination_by structural tf

/-- Oracle check: does a `.group`-free resolved `.jnz` arm collapse under `facts` (via `pcStep` and
nested resolved `.jnz`s) down to `≤ emitRem` emitted pure nodes? -/
def checkOracleResolvedTail {rs : List Ty} (facts : List BoolFact)
    (inD : Nat) (inE : Trie ((t : Ty) × PVal K t)) (outD emitRem fuel : Nat)
    (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      Nat.casesOn fuel false fun f =>
        let opW : Op (PVal K) ts :=
          ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
        PCStep.casesOn (pcStep opW facts outD)
          (fun res =>
            checkOracleResolvedTail facts (inD + ts.length) (insertTupEnv inD inE res)
              outD emitRem f k)
          (fun _ wrap =>
            Nat.casesOn emitRem false fun e =>
              checkOracleResolvedTail facts (inD + ts.length)
                (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) e f k))
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun c t e =>
      Nat.casesOn fuel false fun f =>
        let cw := resolveEnvArg inD inE c (fun _ => .imm default)
        Option.casesOn (resolveBool? facts cw) false fun b =>
          Bool.casesOn b
            (checkOracleResolvedTail facts inD inE outD emitRem f e)
            (checkOracleResolvedTail facts inD inE outD emitRem f t))
    (fun _ _ => emitRem > 0) (fun _ => emitRem > 0) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf

/-- Oracle check: does jump-site `facts` resolve target block head `.jnz` (including multi-arm
sign/constant dispatch cascades) to a `≤ 3`-node arm? -/
def checkOracleInlineArm {rs : List Ty} (facts : List BoolFact)
    (inD : Nat) (inE : Trie ((t : Ty) × PVal K t)) (outD fuel : Nat) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      Nat.casesOn fuel false fun f =>
        let opW : Op (PVal K) ts :=
          ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
        PCStep.casesOn (pcStep opW facts outD)
          (fun res =>
            checkOracleInlineArm facts (inD + ts.length) (insertTupEnv inD inE res) outD f k)
          (fun _ wrap =>
            checkOracleInlineArm facts (inD + ts.length)
              (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) f k))
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false)
    (fun c t e =>
      let cw := resolveEnvArg inD inE c (fun _ => .imm default)
      Option.casesOn (resolveBool? facts cw) false fun b =>
        Bool.casesOn b
          (checkOracleResolvedTail facts inD inE outD 3 fuel e)
          (checkOracleResolvedTail facts inD inE outD 3 fuel t))
    (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
    (fun _ k => Nat.casesOn fuel false fun f => checkOracleInlineArm facts inD inE outD f k)
termination_by structural tf

/-- Parameter argument descriptor for untrusted forward phi-fact translation at `.jump`. -/
inductive ParamArg : Type
  | boolImm (pid : Nat) (b : Bool)
  | boolKey (pid : Nat) (k : FKey .bool)
  | bitsSym (pid : Nat) (w : Nat) (s : SymBits w) (fk? : Option (FKey (.bits w)))

/-- Extract parameter argument descriptors for target parameter IDs `[pid, pid + ts.length)`. -/
def extractParamArgs (pid : Nat) {ts : List Ty} : Tup (Arg (PVal K)) ts → List ParamArg :=
  List.casesOn (motive := fun s => Tup (Arg (PVal K)) s → List ParamArg) ts (fun _ => [])
    fun t _ xs =>
      let rest := extractParamArgs (pid + 1) xs.2
      Ty.casesOn (motive := fun u => Arg (PVal K) u → List ParamArg) t
        (fun a =>
          Arg.casesOn (pOut a)
            (fun _ => Option.casesOn (pFKey a) rest fun k => .boolKey pid k :: rest)
            fun b => .boolImm pid b :: rest)
        (fun w a => Option.casesOn (symBits? a) rest fun s => .bitsSym pid w s (pFKey a) :: rest)
        (fun _ _ => rest) (fun _ _ _ => rest) xs.1
termination_by structural ts

/-- Find the first target parameter matching `k : FKey t`. -/
def mapFKeyToParam (pargs : List ParamArg) {t : Ty} (k : FKey t) : Option (FKey t) :=
  List.casesOn pargs none fun pa rest =>
    ParamArg.casesOn pa
      (fun pid b =>
        Ty.casesOn (motive := fun u => FKey u → Option (FKey u)) t
          (fun kb => Arg.casesOn kb (fun _ => mapFKeyToParam rest kb) fun b' =>
            if b == b' then some (.var pid) else mapFKeyToParam rest (.imm b'))
          (fun _ kx => mapFKeyToParam rest kx)
          (fun _ kx => mapFKeyToParam rest kx)
          (fun _ _ kx => mapFKeyToParam rest kx) k)
      (fun pid k' =>
        Ty.casesOn (motive := fun u => FKey u → Option (FKey u)) t
          (fun kb => if fKeyBeq kb k' then some (.var pid) else mapFKeyToParam rest kb)
          (fun _ kx => mapFKeyToParam rest kx)
          (fun _ kx => mapFKeyToParam rest kx)
          (fun _ _ kx => mapFKeyToParam rest kx) k)
      (fun pid w' _ fk? =>
        Option.casesOn fk? (mapFKeyToParam rest k) fun k' =>
          Ty.casesOn (motive := fun u => FKey u → Option (FKey u)) t
            (fun kx => mapFKeyToParam rest kx)
            (fun w kw =>
              if h : w' = w then
                if fKeyBeq kw (h ▸ k') then some (.var pid) else mapFKeyToParam rest kw
              else mapFKeyToParam rest kw)
            (fun _ kx => mapFKeyToParam rest kx)
            (fun _ _ kx => mapFKeyToParam rest kx) k)
termination_by structural pargs

/-- Find the first target parameter matching `s : SymBits w` (directly or under `zext`/`sext`). -/
def mapSymToParam (pargs : List ParamArg) {w : Nat} (s : SymBits w) : Option (SymBits w) :=
  let rec findExact (xs : List ParamArg) : Option (SymBits w) :=
    List.casesOn xs none fun pa rest =>
      ParamArg.casesOn pa (fun _ _ => findExact rest) (fun _ _ => findExact rest)
        fun pid w' s' _ =>
          if h : w' = w then
            if symBitsBeq s (h ▸ s') then some (.fkey (.var pid)) else findExact rest
          else findExact rest
  Option.casesOn (findExact pargs)
    (SymBits.casesOn s (fun _ => none) fun kind m w' hle src =>
      (mapFKeyToParam pargs src).map fun src' => .ext kind m w' hle src')
    some

/-- Forward-translate caller `facts` across `.jump` arguments `rargs` into target block parameter
namespace `[0, baseD + ts.length)`. Untrusted oracle helper. -/
def translateFactsForJump (baseD : Nat) (facts : List BoolFact) {ts : List Ty}
    (rargs : Tup (Arg (PVal K)) ts) : List BoolFact :=
  let pargs := extractParamArgs baseD rargs
  let direct : List BoolFact := pargs.filterMap fun pa =>
    ParamArg.casesOn pa
      (fun pid b => some (.varEq pid b))
      (fun pid k => Arg.casesOn k
        (fun id => if id < baseD then some (.cmpBool .eq (.var pid) (.var id)) else none)
        fun _ => none)
      (fun pid w s _ =>
        if symBitsScoped baseD s then some (.cmpBits .eq w (.fkey (.var pid)) s) else none)
  let translated : List BoolFact := facts.flatMap fun f =>
    BoolFact.casesOn f
      (fun i c =>
        let keep := if i < baseD then [f] else []
        let mapped := pargs.filterMap fun pa =>
          ParamArg.casesOn pa (fun _ _ => none)
            (fun pid k => Arg.casesOn k (fun j => if j == i then some (.varEq pid c) else none)
              fun _ => none)
            (fun _ _ _ _ => none)
        keep ++ mapped)
      (fun o w l r =>
        let lOpts := (if symBitsScoped baseD l then [l] else []) ++ (mapSymToParam pargs l).toList
        let rOpts := (if symBitsScoped baseD r then [r] else []) ++ (mapSymToParam pargs r).toList
        let base := lOpts.flatMap fun l' => rOpts.filterMap fun r' =>
          if symBitsBeq l' r' then none else some (.cmpBits o w l' r')
        let nzExtra :=
          if o == .ne then
            SymBits.casesOn (motive := fun w' _ => List (SymBits w') → List BoolFact) r
              (fun {w'} kr ls => Arg.casesOn kr (fun _ => []) fun c =>
                if c == 0#w' then
                  Option.casesOn (mapSymToParam pargs (.fkey (.imm (0#w')))) [] fun pz =>
                    ls.filterMap fun l' =>
                      if symBitsBeq l' pz then none else some (.cmpBits .ugt w' l' pz)
                else [])
              (fun _ _ _ _ _ _ => []) lOpts
          else []
        base ++ nzExtra)
      (fun o l r =>
        let lOpts := (if fKeyScoped baseD l then [l] else []) ++ (mapFKeyToParam pargs l).toList
        let rOpts := (if fKeyScoped baseD r then [r] else []) ++ (mapFKeyToParam pargs r).toList
        lOpts.flatMap fun l' => rOpts.filterMap fun r' =>
          if fKeyBeq l' r' then none else some (.cmpBool o l' r'))
  let scopedFs := (translated ++ direct).filter (boolFactScoped (baseD + ts.length))
  (dedupFacts scopedFs).take 48

mutual
/-- Collect incoming path facts (including phi-translated block-param facts) at all reachable
`.jump` sites targeting blocks `[baseLvl, baseLvl + nBlks)` of a `.group` at depth `baseD`. -/
def collectGroupJumps {rs : List Ty} (baseD baseLvl nBlks nl : Nat) (facts : List BoolFact)
    (tf : TFlat rs) (inD : Nat) (inE : Trie ((t : Ty) × PVal K t)) (outD : Nat)
    (acc : List (Option (List BoolFact))) : List (Option (List BoolFact)) :=
  TFlat.casesOn (motive_1 := fun _ => List (Option (List BoolFact))) tf
    (fun {ts} op k =>
      let opW : Op (PVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
      PCStep.casesOn (pcStep opW facts outD)
        (fun res =>
          collectGroupJumps baseD baseLvl nBlks nl facts k (inD + ts.length)
            (insertTupEnv inD inE res) outD acc)
        (fun _ wrap =>
          collectGroupJumps baseD baseLvl nBlks nl facts k (inD + ts.length)
            (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) acc))
    (fun _ k =>
      collectGroupJumps baseD baseLvl nBlks nl facts k (inD + 1)
        (inE.insert inD ⟨i64, PVal.fresh i64 outD outD⟩) (outD + 1) acc)
    (fun _ k =>
      collectGroupJumps baseD baseLvl nBlks nl facts k (inD + 1)
        (inE.insert inD ⟨i64, PVal.fresh i64 outD outD⟩) (outD + 1) acc)
    (fun t _ k =>
      collectGroupJumps baseD baseLvl nBlks nl facts k (inD + 1)
        (inE.insert inD ⟨t, PVal.fresh t outD outD⟩) (outD + 1) acc)
    (fun _ _ k => collectGroupJumps baseD baseLvl nBlks nl facts k inD inE outD acc)
    (fun _ _ bs _ k _ =>
      collectGroupJumps baseD baseLvl nBlks nl facts k (inD + bs.length)
        (insertTupEnv inD inE (freshPVals bs (Tup.levels bs outD) outD)) (outD + bs.length) acc)
    (fun _ _ bs _ _ k =>
      collectGroupJumps baseD baseLvl nBlks nl facts k (inD + bs.length)
        (insertTupEnv inD inE (freshPVals bs (Tup.levels bs outD) outD)) (outD + bs.length) acc)
    (fun _ _ bs _ k =>
      collectGroupJumps baseD baseLvl nBlks nl facts k (inD + bs.length)
        (insertTupEnv inD inE (freshPVals bs (Tup.levels bs outD) outD)) (outD + bs.length) acc)
    (fun _ _ ts _ k =>
      collectGroupJumps baseD baseLvl nBlks nl facts k (inD + ts.length)
        (insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)) (outD + ts.length) acc)
    (fun c t e =>
      let cw := resolveEnvArg inD inE c (fun _ => .imm default)
      Option.casesOn (resolveBool? facts cw)
        (let info := pInfo cw
         let acc1 := collectGroupJumps baseD baseLvl nBlks nl (pushFacts info.tf facts) t
           inD inE outD acc
         collectGroupJumps baseD baseLvl nBlks nl (pushFacts info.ff facts) e inD inE outD acc1)
        fun b => Bool.casesOn b
          (collectGroupJumps baseD baseLvl nBlks nl facts e inD inE outD acc)
          (collectGroupJumps baseD baseLvl nBlks nl facts t inD inE outD acc))
    (fun j args =>
      if j < nl then
        let lvl := nl - 1 - j
        if lvl ≥ baseLvl && lvl < baseLvl + nBlks then
          let idx := lvl - baseLvl
          let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
          let scopedFs := translateFactsForJump baseD facts rargs
          let prev := listGetD none idx acc
          let next := Option.casesOn prev (some scopedFs) fun pf =>
            some (intersectFacts pf scopedFs)
          listSetOpt idx next acc
        else acc
      else acc)
    (fun _ => acc) (fun _ _ _ => acc) acc
    (fun {sig} bs k =>
      let nl' := nl + sig.length
      let acc1 := collectGroupJumpsB baseD baseLvl nBlks nl' facts bs inD inE outD acc
      collectGroupJumps baseD baseLvl nBlks nl' facts k inD inE outD acc1)
termination_by structural tf

/-- Block-list companion of `collectGroupJumps`. -/
def collectGroupJumpsB {rs : List Ty} (baseD baseLvl nBlks nl : Nat) (facts : List BoolFact)
    {sig : List (List Ty)} (bs : TBlocks rs sig) (inD : Nat) (inE : Trie ((t : Ty) × PVal K t))
    (outD : Nat) (acc : List (Option (List BoolFact))) : List (Option (List BoolFact)) :=
  TBlocks.casesOn (motive_2 := fun _ _ => List (Option (List BoolFact))) bs acc
    fun {ts} {_} b rest =>
      let acc1 := collectGroupJumps baseD baseLvl nBlks nl facts b (inD + ts.length)
        (insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)) (outD + ts.length) acc
      collectGroupJumpsB baseD baseLvl nBlks nl facts rest inD inE outD acc1
termination_by structural bs
end

set_option genCtorIdx true in
mutual
/-- Structural plan guiding cross-block dominating path facts and guard-head jump threading. -/
inductive CrossPlan : Type
  | leaf
  | node1 (k : CrossPlan)
  | node2 (t e : CrossPlan)
  | jump (tryInl : Bool)
  | group (blkFacts : List (List BoolFact)) (blkInl : List Bool)
      (bs : CrossPlanB) (k : CrossPlan)
  deriving Inhabited

/-- Block-list companion of `CrossPlan`. -/
inductive CrossPlanB : Type
  | nil
  | cons (b : CrossPlan) (bs : CrossPlanB)
  deriving Inhabited
end

/-- Oracle block context recorded during `buildCrossPlan`. -/
structure OracleBlk (rs : List Ty) where
  ts : List Ty
  body : TFlat rs
  inD : Nat
  inE : Trie ((t : Ty) × PVal K t)
  canInl : Bool

mutual
/-- Build initial `CrossPlan` on `TFlat rs` via bounded all-pred fact fixpoint & head checks. -/
def buildCrossPlan {rs : List Ty} (nl : Nat) (facts : List BoolFact)
    (tf : TFlat rs) (inD : Nat) (inE : Trie ((t : Ty) × PVal K t)) (outD : Nat)
    (env : List (Option (OracleBlk rs))) : CrossPlan :=
  TFlat.casesOn (motive_1 := fun _ => CrossPlan) tf
    (fun {ts} op k =>
      let opW : Op (PVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
      PCStep.casesOn (pcStep opW facts outD)
        (fun res =>
          .node1 (buildCrossPlan nl facts k (inD + ts.length) (insertTupEnv inD inE res) outD env))
        (fun _ wrap =>
          .node1 (buildCrossPlan nl facts k (inD + ts.length)
            (insertTupEnv inD inE (wrap (Tup.levels ts outD))) (outD + ts.length) env)))
    (fun _ k =>
      .node1 (buildCrossPlan nl facts k (inD + 1)
        (inE.insert inD ⟨i64, PVal.fresh i64 outD outD⟩) (outD + 1) env))
    (fun _ k =>
      .node1 (buildCrossPlan nl facts k (inD + 1)
        (inE.insert inD ⟨i64, PVal.fresh i64 outD outD⟩) (outD + 1) env))
    (fun t _ k =>
      .node1 (buildCrossPlan nl facts k (inD + 1)
        (inE.insert inD ⟨t, PVal.fresh t outD outD⟩) (outD + 1) env))
    (fun _ _ k => .node1 (buildCrossPlan nl facts k inD inE outD env))
    (fun _ _ bs _ k _ =>
      .node1 (buildCrossPlan nl facts k (inD + bs.length)
        (insertTupEnv inD inE (freshPVals bs (Tup.levels bs outD) outD)) (outD + bs.length) env))
    (fun _ _ bs _ _ k =>
      .node1 (buildCrossPlan nl facts k (inD + bs.length)
        (insertTupEnv inD inE (freshPVals bs (Tup.levels bs outD) outD)) (outD + bs.length) env))
    (fun _ _ bs _ k =>
      .node1 (buildCrossPlan nl facts k (inD + bs.length)
        (insertTupEnv inD inE (freshPVals bs (Tup.levels bs outD) outD)) (outD + bs.length) env))
    (fun _ _ ts body k =>
      .node2
        (buildCrossPlan 1 facts body (inD + 1)
          (inE.insert inD ⟨i64, PVal.fresh i64 outD outD⟩) (outD + 1) [none])
        (buildCrossPlan nl facts k (inD + ts.length)
          (insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)) (outD + ts.length) env))
    (fun c t e =>
      let cw := resolveEnvArg inD inE c (fun _ => .imm default)
      let info := pInfo cw
      let (ft, fe) := match resolveBool? facts cw with
        | some true | some false => (facts, facts)
        | none => (pushFacts info.tf facts, pushFacts info.ff facts)
      .node2 (buildCrossPlan nl ft t inD inE outD env)
        (buildCrossPlan nl fe e inD inE outD env))
    (fun {ts} j args =>
      let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
      let tryInl :=
        if j < nl then
          Option.casesOn (listGetD none j env) false fun ctx =>
            if h : ctx.ts = ts then
              if ctx.canInl then
                let pvs : Tup (PVal K) ctx.ts := toPVals (h ▸ rargs)
                let inE_blk := insertTupEnv ctx.inD ctx.inE pvs
                let blkFacts := facts.filter (boolFactScoped outD)
                checkOracleInlineArm blkFacts (ctx.inD + ctx.ts.length) inE_blk outD 15 ctx.body
              else false
            else false
        else false
      .jump tryInl)
    (fun _ => .leaf) (fun _ _ _ => .leaf) .leaf
    (fun {sig'} bs' k' =>
      (fun (sig : List (List Ty)) (bs : TBlocks rs sig) (k : TFlat rs) =>
        let n := sig.length
        let nl' := nl + n
        let outerScoped := facts.filter (boolFactScoped outD)
        let rec fixBlkFacts (round : Nat) (cur : List (Option (List BoolFact))) :
            List (Option (List BoolFact)) :=
          Nat.casesOn round cur fun r =>
            let accK :=
              collectGroupJumps outD nl n nl' outerScoped k inD inE outD (List.replicate n none)
            let rec scanBs (rem : List (Option (List BoolFact))) {s : List (List Ty)}
                (bsCur : TBlocks rs s) (a : List (Option (List BoolFact))) :
                List (Option (List BoolFact)) :=
              TBlocks.casesOn (motive_2 := fun _ _ => List (Option (List BoolFact))) bsCur a
                fun {ts} {_} b bs' =>
                  List.casesOn rem a fun o rem' =>
                    Option.casesOn o (scanBs rem' bs' a) fun fs =>
                      let inD' := inD + ts.length
                      let inE' := insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)
                      let a' := collectGroupJumps outD nl n nl' fs b inD' inE' (outD + ts.length) a
                      scanBs rem' bs' a'
            fixBlkFacts r (mergeFactLists cur (scanBs cur bs accK))
        let blkFactsArr := fixBlkFacts (min (n + 4) 12) (List.replicate n none)
        let rec finalizeBlkFacts (sigCur : List (List Ty))
            (os : List (Option (List BoolFact))) : List (List BoolFact) :=
          List.casesOn sigCur [] fun ts sig' =>
            List.casesOn os
              ((outerScoped.filter (boolFactScoped (outD + ts.length))).take 32 ::
                finalizeBlkFacts sig' [])
              fun o os' =>
                ((o.getD outerScoped).filter (boolFactScoped (outD + ts.length))).take 32 ::
                  finalizeBlkFacts sig' os'
        let blkFacts : List (List BoolFact) := finalizeBlkFacts sig blkFactsArr
        let rec mkCtxs (bfs : List (List BoolFact)) {s : List (List Ty)} (bsCur : TBlocks rs s) :
            List (Option (OracleBlk rs)) × List Bool :=
          TBlocks.casesOn (motive_2 := fun _ _ => List (Option (OracleBlk rs)) × List Bool) bsCur
            ([], []) fun {ts} {_} b bs' =>
              let fs := bfs.headD []
              let inD' := inD + ts.length
              let inE' := insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)
              let canInl := checkThreadableHead fs inD' inE' (outD + ts.length) 6 b
              let (ctxs, inls) := mkCtxs bfs.tail bs'
              (some ⟨ts, b, inD, inE, canInl⟩ :: ctxs, canInl :: inls)
        let (newCtxs, blkInl) := mkCtxs blkFacts bs
        let env' := newCtxs.reverse ++ env
        .group blkFacts blkInl (buildCrossPlanB nl' blkFacts bs inD inE outD env')
          (buildCrossPlan nl' facts k inD inE outD env')) sig' bs' k')
termination_by structural tf

/-- Block-list companion of `buildCrossPlan`. -/
def buildCrossPlanB {rs : List Ty} (nl : Nat) (bfs : List (List BoolFact))
    {sig : List (List Ty)} (bs : TBlocks rs sig) (inD : Nat) (inE : Trie ((t : Ty) × PVal K t))
    (outD : Nat) (env : List (Option (OracleBlk rs))) : CrossPlanB :=
  TBlocks.casesOn (motive_2 := fun _ _ => CrossPlanB) bs .nil fun {ts} {_} b rest =>
    let fs := bfs.headD []
    let inD' := inD + ts.length
    let inE' := insertTupEnv inD inE (freshPVals ts (Tup.levels ts outD) outD)
    .cons (buildCrossPlan nl fs b inD' inE' (outD + ts.length) env)
      (buildCrossPlanB nl bfs.tail rest inD inE outD env)
termination_by structural bs
end

/-! ### Verified PHOAS validator & rewriter (`validateCrossPlan`, `rewriteCrossPlan`) -/

/-- Validated jump target carrying its optional output label, lexical depth bound, and entry
dominating path facts. -/
structure CrossTarget (L : List Ty → Type) (ts : List Ty) where
  out : Option (L ts)
  baseD : Nat
  reqFacts : List BoolFact

/-- Full label representation for `rewriteCrossPlan`: jump target + optional guard-head inliner. -/
structure CrossLabel (V : Ty → Type) (L : List Ty → Type) (rs : List Ty) (ts : List Ty) where
  target : CrossTarget L ts
  inline? : List BoolFact → Nat → Tup (PVal (CTOptV V)) ts → Option (Expr V L rs)

/-- Build dummy `none` labels for inner `.group` validation inside `validateCrossInlineHead`. -/
def plainCrossLabelsNone {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (next : Nat)
    (sig : List (List Ty)) : Tup (CrossLabel V L rs) sig :=
  List.casesOn (motive := fun s => Tup (CrossLabel V L rs) s) sig () fun _ sig' =>
    (⟨⟨none, next, []⟩, fun _ _ _ => none⟩, plainCrossLabelsNone next sig')
termination_by structural sig

/-- Wrap inner `.group` labels `Js : Tup L sig` with empty `reqFacts` for
`rewriteCrossInlineHead`. -/
def plainCrossLabelsSome {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (next : Nat)
    {sig : List (List Ty)} : Tup L sig → Tup (CrossLabel V L rs) sig :=
  List.casesOn (motive := fun s => Tup L s → Tup (CrossLabel V L rs) s) sig (fun _ => ())
    fun _ _ xs => (⟨⟨some xs.1, next, []⟩, fun _ _ _ => none⟩, plainCrossLabelsSome next xs.2)
termination_by structural sig

/-- Validate a `.group`-free inlined arm / tiny forwarder body, verifying every jump satisfies
`baseD ≤ next` and `factsSubset reqFacts facts`. -/
def validateCrossTail {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → List BoolFact → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs → Bool
  | next, facts, .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => validateCrossTail next facts (k res)
    | .emit _ wrap => validateCrossTail (next + ts.length) facts (k (wrap (noneOptTup ts)))
  | next, facts, .roAddr _ k | next, facts, .fnAddr _ k =>
    validateCrossTail (next + 1) facts (k (PVal.fresh i64 none next))
  | next, facts, .load t _ k => validateCrossTail (next + 1) facts (k (PVal.fresh t none next))
  | next, facts, .store _ _ k => validateCrossTail next facts k
  | next, facts, .call _ (bs := bs) _ k _
  | next, facts, .callTable _ (bs := bs) _ _ k
  | next, facts, .callInd (bs := bs) _ _ k =>
    validateCrossTail (next + bs.length) facts (k (freshPVals bs (noneOptTup bs) next))
  | next, facts, .jnz c t e =>
    match resolveBool? facts c with
    | some true => validateCrossTail next facts t
    | some false => validateCrossTail next facts e
    | none =>
      let info := pInfo c
      validateCrossTail next (pushFacts info.tf facts) t &&
      validateCrossTail next (pushFacts info.ff facts) e
  | next, facts, .jump j args =>
    let rargs := resolveBoolArgs facts args
    j.target.baseD ≤ next && factsImpliedAtJump j.target.baseD facts rargs j.target.reqFacts
  | _, _, .ret _ | _, _, .exit _ _ | _, _, .hlt => true
  | _, _, .group _ _ | _, _, .stackalloc _ _ _ _ => false

set_option backward.match.sparseCases true in
/-- Emit a validated `.group`-free inlined arm / tiny forwarder body. -/
def rewriteCrossTail {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Nat → List BoolFact → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs → Expr V L rs
  | next, facts, .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => rewriteCrossTail next facts (k res)
    | .emit op' wrap =>
      match toRealOp? op' with
      | some rop' =>
        .let_ rop' fun xs => rewriteCrossTail (next + ts.length) facts (k (wrap (toOptTup xs)))
      | none => .hlt
  | next, facts, .roAddr sym k =>
    .roAddr sym fun p => rewriteCrossTail (next + 1) facts (k (PVal.fresh i64 (some p) next))
  | next, facts, .fnAddr sym k =>
    .fnAddr sym fun p => rewriteCrossTail (next + 1) facts (k (PVal.fresh i64 (some p) next))
  | next, facts, .load t a k =>
    match toRealArg? (pOut a) with
    | some ra =>
      .load t ra fun v => rewriteCrossTail (next + 1) facts (k (PVal.fresh t (some v) next))
    | none => .hlt
  | next, facts, .store v a k =>
    match toRealArg? (pOut v), toRealArg? (pOut a) with
    | some rv, some ra => .store rv ra (rewriteCrossTail next facts k)
    | _, _ => .hlt
  | next, facts, .call f (bs := bs) (hint := h) args k =>
    match toRealArgs? (tupPOut args) with
    | some rargs =>
      .call f (hint := h) rargs fun xs =>
        rewriteCrossTail (next + bs.length) facts (k (freshOptPVals bs xs next))
    | none => .hlt
  | next, facts, .callTable tbl (bs := bs) idx args k =>
    match toRealArg? (pOut idx), toRealArgs? (tupPOut args) with
    | some ridx, some rargs =>
      .callTable tbl ridx rargs fun xs =>
        rewriteCrossTail (next + bs.length) facts (k (freshOptPVals bs xs next))
    | _, _ => .hlt
  | next, facts, .callInd (bs := bs) fn args k =>
    match toRealArg? (pOut fn), toRealArgs? (tupPOut args) with
    | some rfn, some rargs =>
      .callInd rfn rargs fun xs =>
        rewriteCrossTail (next + bs.length) facts (k (freshOptPVals bs xs next))
    | _, _ => .hlt
  | next, facts, .jnz c t e =>
    match resolveBool? facts c with
    | some true => rewriteCrossTail next facts t
    | some false => rewriteCrossTail next facts e
    | none =>
      match toRealArg? (pOut c) with
      | some rc =>
        let info := pInfo c
        .jnz rc (rewriteCrossTail next (pushFacts info.tf facts) t)
          (rewriteCrossTail next (pushFacts info.ff facts) e)
      | none => .hlt
  | _, facts, .jump j args =>
    match j.target.out, tupPOutReal? (resolveBoolArgs facts args) with
    | some jl, some rargs => .jump jl rargs
    | _, _ => .hlt
  | _, facts, .ret vs =>
    match tupPOutReal? (resolveBoolArgs facts vs) with
    | some rvs => .ret rvs
    | none => .hlt
  | _, facts, .exit f args =>
    match tupPOutReal? (resolveBoolArgs facts args) with
    | some rargs => .exit f rargs
    | none => .hlt
  | _, _, .hlt => .hlt
  | _, _, .group _ _ | _, _, .stackalloc _ _ _ _ => .hlt

/-- Block-list companion of `validateCrossTail`. -/
def validateCrossTailB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) {sig : List (List Ty)}
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) : Bool :=
  Blocks.casesOn (motive_2 := fun _ _ => Bool) bs true fun {ts} {_} b rest =>
    validateCrossTail (next + ts.length) facts (b (freshPVals ts (noneOptTup ts) next)) &&
    validateCrossTailB next facts rest
termination_by structural bs

/-- Block-list companion of `rewriteCrossTail`. -/
def rewriteCrossTailB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) {sig : List (List Ty)}
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) : Blocks V L rs sig :=
  Blocks.casesOn (motive_2 := fun s _ => Blocks V L rs s) bs .nil fun {ts} {_} b rest =>
    .cons (fun xs => rewriteCrossTail (next + ts.length) facts (b (freshOptPVals ts xs next)))
      (rewriteCrossTailB next facts rest)
termination_by structural bs

/-- Validate a bounded guard-head inline snippet ending at a resolved `.jnz`. -/
def validateCrossInlineHead {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fuel next : Nat) (facts : List BoolFact)
    (e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) : Bool :=
  Nat.casesOn fuel false fun fuel' =>
    Expr.casesOn (motive_1 := fun _ => Bool) e
      (fun {ts} op k =>
        match pcStep op facts next with
        | .elim res => validateCrossInlineHead fuel' next facts (k res)
        | .emit _ wrap =>
          validateCrossInlineHead fuel' (next + ts.length) facts (k (wrap (noneOptTup ts))))
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
      (fun _ _ _ _ _ => false)
      (fun c t e =>
        match resolveBool? facts c with
        | some true => validateCrossTail next facts t
        | some false => validateCrossTail next facts e
        | none => false)
      (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
      (fun {innerSig} bs k =>
        let lsIn := plainCrossLabelsNone next innerSig
        validateCrossTailB next facts (bs lsIn) &&
          validateCrossInlineHead fuel' next facts (k lsIn))
termination_by structural fuel

/-- Emit a validated guard-head inline snippet ending at a resolved `.jnz`. -/
def rewriteCrossInlineHead {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (fuel next : Nat) (facts : List BoolFact)
    (e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) : Expr V L rs :=
  Nat.casesOn fuel .hlt fun fuel' =>
    Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun {ts} op k =>
        match pcStep op facts next with
        | .elim res => rewriteCrossInlineHead fuel' next facts (k res)
        | .emit op' wrap =>
          match toRealOp? op' with
          | some rop' =>
            .let_ rop' fun xs =>
              rewriteCrossInlineHead fuel' (next + ts.length) facts (k (wrap (toOptTup xs)))
          | none => .hlt)
      (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt)
      (fun _ _ _ _ _ => .hlt)
      (fun c t e =>
        match resolveBool? facts c with
        | some true => rewriteCrossTail next facts t
        | some false => rewriteCrossTail next facts e
        | none => .hlt)
      (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt
      (fun bs k =>
        .group
          (fun Js_in => rewriteCrossTailB next facts (bs (plainCrossLabelsSome next Js_in)))
          (fun Js_in => rewriteCrossInlineHead fuel' next facts
            (k (plainCrossLabelsSome next Js_in))))
termination_by structural fuel

/-- Attach a validated guard-head inline closure onto label `l` when `inlFlag = true`. -/
def tryMakeCrossInline {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    (inlFlag : Bool)
    (b : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs)
    (l : CrossLabel V L rs ts) : CrossLabel V L rs ts :=
  if !inlFlag then l
  else
    ⟨l.target, fun facts0 next0 args0 =>
      let facts := facts0.filter (boolFactScoped next0)
      if validateCrossInlineHead 16 next0 facts (b args0) then
        some (rewriteCrossInlineHead 16 next0 facts (b args0))
      else none⟩

/-- Build `CrossLabel` tuple with `inline? := none` and per-block `reqFacts` from `bfs`. -/
def buildCrossTargets {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) {sig : List (List Ty)} :
    Tup L sig → Tup (CrossLabel V L rs) sig :=
  List.casesOn (motive := fun s => Tup L s → Tup (CrossLabel V L rs) s) sig (fun _ => ())
    fun _ _ xs =>
      (⟨⟨some xs.1, next, bfs.headD []⟩, fun _ _ _ => none⟩,
       buildCrossTargets next bfs.tail xs.2)
termination_by structural sig

/-- Build dummy `CrossLabel V L rs` targets with `out := none` for `validateCrossPlan`. -/
def buildCrossValidTargets {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (next : Nat)
    (bfs : List (List BoolFact)) (sig : List (List Ty)) : Tup (CrossLabel V L rs) sig :=
  List.casesOn (motive := fun s => Tup (CrossLabel V L rs) s) sig () fun _ sig' =>
    (⟨⟨none, next, bfs.headD []⟩, fun _ _ _ => none⟩,
     buildCrossValidTargets next bfs.tail sig')
termination_by structural sig

/-- Attach guard-head inline closures onto `lsNoInl` according to `blkInl`. -/
def attachCrossInlines {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (blkInl : List Bool) {sig : List (List Ty)}
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) :
    Tup (CrossLabel V L rs) sig → Tup (CrossLabel V L rs) sig :=
  Blocks.casesOn
    (motive_2 := fun s _ => Tup (CrossLabel V L rs) s → Tup (CrossLabel V L rs) s) bs
    (fun _ => ())
    fun b rest xs =>
      List.casesOn blkInl (xs.1, attachCrossInlines [] rest xs.2) fun inl inls =>
        (tryMakeCrossInline inl b xs.1, attachCrossInlines inls rest xs.2)
termination_by structural bs

/-- Fallback `.hlt` blocks for mismatched plan branches rejected by `validateCrossPlan`. -/
def mkCrossHltBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (sig : List (List Ty)) : Blocks V L rs sig :=
  List.casesOn (motive := fun s => Blocks V L rs s) sig .nil fun _ sig' =>
    .cons (fun _ => .hlt) (mkCrossHltBlocks sig')
termination_by structural sig

mutual
/-- Validate `CrossPlan` linearly against PHOAS `Expr`, checking block fact scoping and every
reachable jump's `baseD ≤ next` and `factsSubset reqFacts facts`. -/
def validateCrossPlan {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) :
    CrossPlan → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs → Bool
  | .node1 pk, .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => validateCrossPlan next facts pk (k res)
    | .emit _ wrap => validateCrossPlan (next + ts.length) facts pk (k (wrap (noneOptTup ts)))
  | .node1 pk, .roAddr _ k | .node1 pk, .fnAddr _ k =>
    validateCrossPlan (next + 1) facts pk (k (PVal.fresh i64 none next))
  | .node1 pk, .load t _ k => validateCrossPlan (next + 1) facts pk (k (PVal.fresh t none next))
  | .node1 pk, .store _ _ k => validateCrossPlan next facts pk k
  | .node1 pk, .call _ (bs := bs) _ k _
  | .node1 pk, .callTable _ (bs := bs) _ _ k
  | .node1 pk, .callInd (bs := bs) _ _ k =>
    validateCrossPlan (next + bs.length) facts pk (k (freshPVals bs (noneOptTup bs) next))
  | .node2 pb pk, .stackalloc _ _ (ts := ts) body k =>
    validateCrossPlan (next + 1) facts pb
      (body (PVal.fresh i64 none next) ⟨⟨none, next, []⟩, fun _ _ _ => none⟩) &&
    validateCrossPlan (next + ts.length) facts pk (k (freshPVals ts (noneOptTup ts) next))
  | .node2 pt pe, .jnz c t e =>
    match resolveBool? facts c with
    | some true => validateCrossPlan next facts pt t
    | some false => validateCrossPlan next facts pe e
    | none =>
      let info := pInfo c
      validateCrossPlan next (pushFacts info.tf facts) pt t &&
      validateCrossPlan next (pushFacts info.ff facts) pe e
  | .jump tryInl, .jump j args =>
    let rargs := resolveBoolArgs facts args
    if tryInl then
      match j.inline? facts next (toPVals rargs) with
      | some _ => true
      | none =>
        j.target.baseD ≤ next && factsImpliedAtJump j.target.baseD facts rargs j.target.reqFacts
    else
      j.target.baseD ≤ next && factsImpliedAtJump j.target.baseD facts rargs j.target.reqFacts
  | .leaf, .ret _ | .leaf, .exit _ _ | .leaf, .hlt => true
  | .group blkFacts blkInl pbs pk, .group (sig := sig) bodies k =>
    (blkFacts.length == sig.length) &&
    (blkInl.length == sig.length) &&
    blkFactsScoped next sig blkFacts &&
    (let lsNoInl := buildCrossValidTargets next blkFacts sig
     let lsBody := attachCrossInlines blkInl (bodies lsNoInl) lsNoInl
     validateCrossPlanB next blkFacts pbs (bodies lsBody) &&
     validateCrossPlan next facts pk (k lsBody))
  | _, _ => false

/-- Block-list companion of `validateCrossPlan`. -/
def validateCrossPlanB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) :
    CrossPlanB → {sig : List (List Ty)} →
    Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig → Bool
  | .nil, [], .nil => true
  | .cons pb pbs, ts :: _, .cons b bs =>
    let fs := bfs.headD []
    validateCrossPlan (next + ts.length) fs pb (b (freshPVals ts (noneOptTup ts) next)) &&
    validateCrossPlanB next bfs.tail pbs bs
  | _, _, _ => false
end

set_option backward.match.sparseCases true in
mutual
/-- Verified single-pass PHOAS rewriter for cross-block facts and guard-head threading. -/
def rewriteCrossPlan {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) (plan : CrossPlan)
    (e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs) : Expr V L rs :=
  CrossPlan.casesOn (motive_1 := fun _ => Expr V L rs) plan
    (Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
      (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
      (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun _ _ => .hlt)
      (fun vs =>
        match tupPOutReal? (resolveBoolArgs facts vs) with | some rvs => .ret rvs | none => .hlt)
      (fun f _ args =>
        match tupPOutReal? (resolveBoolArgs facts args) with
        | some rargs => .exit f rargs
        | none => .hlt)
      .hlt (fun _ _ => .hlt))
    (fun pk =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun {ts} op k =>
          match pcStep op facts next with
          | .elim res => rewriteCrossPlan next facts pk (k res)
          | .emit op' wrap =>
            match toRealOp? op' with
            | some rop' =>
              .let_ rop' fun xs =>
                rewriteCrossPlan (next + ts.length) facts pk (k (wrap (toOptTup xs)))
            | none => .hlt)
        (fun sym k =>
          .roAddr sym fun p =>
            rewriteCrossPlan (next + 1) facts pk (k (PVal.fresh i64 (some p) next)))
        (fun sym k =>
          .fnAddr sym fun p =>
            rewriteCrossPlan (next + 1) facts pk (k (PVal.fresh i64 (some p) next)))
        (fun t a k =>
          match toRealArg? (pOut a) with
          | some ra =>
            .load t ra fun v =>
              rewriteCrossPlan (next + 1) facts pk (k (PVal.fresh t (some v) next))
          | none => .hlt)
        (fun v a k =>
          match toRealArg? (pOut v), toRealArg? (pOut a) with
          | some rv, some ra => .store rv ra (rewriteCrossPlan next facts pk k)
          | _, _ => .hlt)
        (fun f _ bs args k h =>
          match toRealArgs? (tupPOut args) with
          | some rargs =>
            .call f (hint := h) rargs fun xs =>
              rewriteCrossPlan (next + bs.length) facts pk (k (freshOptPVals bs xs next))
          | none => .hlt)
        (fun tbl _ bs idx args k =>
          match toRealArg? (pOut idx), toRealArgs? (tupPOut args) with
          | some ridx, some rargs =>
            .callTable tbl ridx rargs fun xs =>
              rewriteCrossPlan (next + bs.length) facts pk (k (freshOptPVals bs xs next))
          | _, _ => .hlt)
        (fun fn _ bs args k =>
          match toRealArg? (pOut fn), toRealArgs? (tupPOut args) with
          | some rfn, some rargs =>
            .callInd rfn rargs fun xs =>
              rewriteCrossPlan (next + bs.length) facts pk (k (freshOptPVals bs xs next))
          | _, _ => .hlt)
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt) (fun _ _ => .hlt)
        (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun pt pe =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt)
        (fun size align {ts} body k =>
          .stackalloc size align
            (fun p d => rewriteCrossPlan (next + 1) facts pt
              (body (PVal.fresh i64 (some p) next) ⟨⟨some d, next, []⟩, fun _ _ _ => none⟩))
            (fun xs => rewriteCrossPlan (next + ts.length) facts pe (k (freshOptPVals ts xs next))))
        (fun c t e =>
          match resolveBool? facts c with
          | some true => rewriteCrossPlan next facts pt t
          | some false => rewriteCrossPlan next facts pe e
          | none =>
            match toRealArg? (pOut c) with
            | some rc =>
              let info := pInfo c
              .jnz rc (rewriteCrossPlan next (pushFacts info.tf facts) pt t)
                (rewriteCrossPlan next (pushFacts info.ff facts) pe e)
            | none => .hlt)
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun tryInl =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun j args =>
          let rargs := resolveBoolArgs facts args
          let fallback (_ : Unit) : Expr V L rs :=
            match j.target.out, tupPOutReal? rargs with
            | some jl, some ra => .jump jl ra
            | _, _ => .hlt
          if tryInl then
            match j.inline? facts next (toPVals rargs) with
            | some e => e
            | none => fallback ()
          else fallback ())
        (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt (fun _ _ => .hlt))
    (fun blkFacts blkInl pbs pk =>
      Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt) (fun _ _ _ _ _ _ => .hlt)
        (fun _ _ _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt) .hlt
        (fun {sig} bodies k =>
          .group (sig := sig)
            (fun Js =>
              let lsNoInl := buildCrossTargets next blkFacts Js
              let lsBody := attachCrossInlines blkInl (bodies lsNoInl) lsNoInl
              rewriteCrossPlanB next blkFacts pbs (bodies lsBody))
            (fun Js =>
              let lsNoInl := buildCrossTargets next blkFacts Js
              let lsBody := attachCrossInlines blkInl (bodies lsNoInl) lsNoInl
              rewriteCrossPlan next facts pk (k lsBody))))
termination_by structural plan

/-- Block-list companion of `rewriteCrossPlan`. -/
def rewriteCrossPlanB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (bfs : List (List BoolFact)) (planB : CrossPlanB) {sig : List (List Ty)}
    (bs : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) : Blocks V L rs sig :=
  CrossPlanB.casesOn (motive_2 := fun _ => Blocks V L rs sig) planB
    (Blocks.casesOn (motive_2 := fun s _ => Blocks V L rs s) bs .nil fun _ _ =>
      mkCrossHltBlocks _)
    fun pb pbs =>
      Blocks.casesOn (motive_2 := fun s _ => Blocks V L rs s) bs .nil fun {ts} {_} b rest =>
        let fs := bfs.headD []
        .cons (fun xs => rewriteCrossPlan (next + ts.length) fs pb (b (freshOptPVals ts xs next)))
          (rewriteCrossPlanB next bfs.tail pbs rest)
termination_by structural planB
end

/-! ### `TFlat` validation & plan refinement shared by `Func.pathCondOpt` and `OptFlatPathCond` -/

/-- `TFlat` jump target metadata mirroring `CrossTarget`. -/
structure CrossTargetFlat (ts : List Ty) where
  outLvl : Nat
  baseD : Nat
  reqFacts : List BoolFact

/-- `TFlat` block-head closure metadata for `CrossLabelFlat`. -/
structure CrossBlkInfoFlat (V : Ty → Type) (rs : List Ty) where
  inD : Nat
  inE : Trie ((t : Ty) × PVal (CTOptV V) t)
  inLD : Nat
  inLE : Trie ((ts : List Ty) × CrossTargetFlat ts)
  body : TFlat rs

/-- `TFlat` label representation mirroring `CrossLabel`. -/
structure CrossLabelFlat (V : Ty → Type) (rs : List Ty) (ts : List Ty) where
  target : CrossTargetFlat ts
  body? : Option (CrossBlkInfoFlat V rs)

/-- Plain inner-`.group` targets for `TFlat` inline validation/rewriting. -/
def plainTargetsFlat (next outLD : Nat) (sig : List (List Ty)) : Tup CrossTargetFlat sig :=
  List.casesOn (motive := fun s => Tup CrossTargetFlat s) sig () fun _ sig' =>
    (⟨outLD, next, []⟩, plainTargetsFlat next (outLD + 1) sig')
termination_by structural sig

/-- Build `CrossLabelFlat` targets matching `buildCrossTargets` / `buildCrossValidTargets`. -/
def buildCrossTargetsFlat {V : Ty → Type} {rs : List Ty} (next : Nat)
    (bfs : List (List BoolFact)) (sig : List (List Ty)) (outLD : Nat) :
    Tup (CrossLabelFlat V rs) sig :=
  List.casesOn (motive := fun s => Tup (CrossLabelFlat V rs) s) sig () fun _ sig' =>
    (⟨⟨outLD, next, bfs.headD []⟩, none⟩,
     buildCrossTargetsFlat next bfs.tail sig' (outLD + 1))
termination_by structural sig

/-- Project `CrossLabelFlat` tuple to `CrossTargetFlat` tuple. -/
def stripCrossTargets {V : Ty → Type} {rs : List Ty} {sig : List (List Ty)} :
    Tup (CrossLabelFlat V rs) sig → Tup CrossTargetFlat sig :=
  List.casesOn (motive := fun s => Tup (CrossLabelFlat V rs) s → Tup CrossTargetFlat s) sig
    (fun _ => ()) fun _ _ xs => (xs.1.target, stripCrossTargets xs.2)
termination_by structural sig

/-- Attach `TFlat` inline block closures matching `attachCrossInlines`. -/
def attachCrossInlinesFlat {V : Ty → Type} {rs : List Ty}
    (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV V) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (blkInl : List Bool) {sig : List (List Ty)} (bs : TBlocks rs sig) :
    Tup (CrossLabelFlat V rs) sig → Tup (CrossLabelFlat V rs) sig :=
  TBlocks.casesOn
    (motive_2 := fun s _ => Tup (CrossLabelFlat V rs) s → Tup (CrossLabelFlat V rs) s) bs
    (fun _ => ())
    fun b rest xs =>
      List.casesOn blkInl (xs.1, attachCrossInlinesFlat inD inE inLD inLE [] rest xs.2)
        fun inl inls =>
          let l' := if inl then { xs.1 with body? := some ⟨inD, inE, inLD, inLE, b⟩ } else xs.1
          (l', attachCrossInlinesFlat inD inE inLD inLE inls rest xs.2)
termination_by structural bs

/-- `TFlat` counterpart of `validateCrossTail`. -/
def validateCrossTailFlat {V : Ty → Type} {rs : List Ty}
    (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV V) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD : Nat) (facts : List BoolFact) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      let opW : Op (PVal (CTOptV V)) ts :=
        ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
      PCStep.casesOn (pcStep opW facts outD)
        (fun res =>
          validateCrossTailFlat (inD + ts.length) (insertTupEnv inD inE res) inLD inLE outD facts k)
        (fun _ wrap =>
          validateCrossTailFlat (inD + ts.length) (insertTupEnv inD inE (wrap (noneOptTup ts)))
            inLD inLE (outD + ts.length) facts k))
    (fun _ k =>
      validateCrossTailFlat (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 none outD⟩)
        inLD inLE (outD + 1) facts k)
    (fun _ k =>
      validateCrossTailFlat (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 none outD⟩)
        inLD inLE (outD + 1) facts k)
    (fun t _ k =>
      validateCrossTailFlat (inD + 1) (inE.insert inD ⟨t, PVal.fresh t none outD⟩)
        inLD inLE (outD + 1) facts k)
    (fun _ _ k => validateCrossTailFlat inD inE inLD inLE outD facts k)
    (fun _ _ bs _ k _ =>
      validateCrossTailFlat (inD + bs.length)
        (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
        inLD inLE (outD + bs.length) facts k)
    (fun _ _ bs _ _ k =>
      validateCrossTailFlat (inD + bs.length)
        (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
        inLD inLE (outD + bs.length) facts k)
    (fun _ _ bs _ k =>
      validateCrossTailFlat (inD + bs.length)
        (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
        inLD inLE (outD + bs.length) facts k)
    (fun _ _ _ _ _ => false)
    (fun c t e =>
      let cw := resolveEnvArg inD inE c (fun _ => .imm default)
      match resolveBool? facts cw with
      | some true => validateCrossTailFlat inD inE inLD inLE outD facts t
      | some false => validateCrossTailFlat inD inE inLD inLE outD facts e
      | none =>
        let info := pInfo cw
        validateCrossTailFlat inD inE inLD inLE outD (pushFacts info.tf facts) t &&
        validateCrossTailFlat inD inE inLD inLE outD (pushFacts info.ff facts) e)
    (fun {ts} j args =>
      let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
      Option.casesOn (resolveLabel inLD inLE ts j) false fun tgt =>
        tgt.baseD ≤ outD && factsImpliedAtJump tgt.baseD facts rargs tgt.reqFacts)
    (fun _ => true) (fun _ _ _ => true) true (fun _ _ => false)
termination_by structural tf

/-- Block-list companion of `validateCrossTailFlat`. -/
def validateCrossTailFlatB {V : Ty → Type} {rs : List Ty}
    (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV V) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD : Nat) (facts : List BoolFact) {sig : List (List Ty)} (bs : TBlocks rs sig) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) bs true fun {ts} {_} b rest =>
    validateCrossTailFlat (inD + ts.length)
      (insertTupEnv inD inE (freshPVals ts (noneOptTup ts) outD))
      inLD inLE (outD + ts.length) facts b &&
    validateCrossTailFlatB inD inE inLD inLE outD facts rest
termination_by structural bs

/-- `TFlat` counterpart of `validateCrossInlineHead`. -/
def validateCrossInlineHeadFlat {V : Ty → Type} {rs : List Ty} (fuel : Nat)
    (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV V) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD : Nat) (facts : List BoolFact) (tf : TFlat rs) : Bool :=
  Nat.casesOn fuel false fun fuel' =>
    TFlat.casesOn (motive_1 := fun _ => Bool) tf
      (fun {ts} op k =>
        let opW : Op (PVal (CTOptV V)) ts :=
          ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
        PCStep.casesOn (pcStep opW facts outD)
          (fun res =>
            validateCrossInlineHeadFlat fuel' (inD + ts.length) (insertTupEnv inD inE res)
              inLD inLE outD facts k)
          (fun _ wrap =>
            validateCrossInlineHeadFlat fuel' (inD + ts.length)
              (insertTupEnv inD inE (wrap (noneOptTup ts)))
              inLD inLE (outD + ts.length) facts k))
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
      (fun _ _ _ _ _ => false)
      (fun c t e =>
        let cw := resolveEnvArg inD inE c (fun _ => .imm default)
        match resolveBool? facts cw with
        | some true => validateCrossTailFlat inD inE inLD inLE outD facts t
        | some false => validateCrossTailFlat inD inE inLD inLE outD facts e
        | none => false)
      (fun _ _ => false) (fun _ => false) (fun _ _ _ => false) false
      (fun {innerSig} bs k =>
        let lsIn := plainTargetsFlat outD 0 innerSig
        let inLD' := inLD + innerSig.length
        let inLE' := insertTupEnv inLD inLE lsIn
        validateCrossTailFlatB inD inE inLD' inLE' outD facts bs &&
        validateCrossInlineHeadFlat fuel' inD inE inLD' inLE' outD facts k)
termination_by structural fuel

/-- Check whether guard-head inline closure validates at jump site in `TFlat`. -/
def inlineHeadOkFlat {V : Ty → Type} {rs ts : List Ty} (jl : CrossLabelFlat V rs ts)
    (facts0 : List BoolFact) (outD : Nat) (args0 : Tup (PVal (CTOptV V)) ts) : Bool :=
  Option.casesOn jl.body? false fun info =>
    let facts := facts0.filter (boolFactScoped outD)
    let inD' := info.inD + ts.length
    let inE' := insertTupEnv info.inD info.inE args0
    validateCrossInlineHeadFlat 16 inD' inE' info.inLD info.inLE outD facts info.body

mutual
/-- Native `TFlat` validator matching `validateCrossPlan` bit-for-bit. -/
def validateCrossPlanFlat {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat UnitV rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD : Nat) (facts : List BoolFact) : CrossPlan → TFlat rs → Bool
  | .node1 pk, .let_ (ts := ts) op k =>
    let opW : Op (PVal (CTOptV UnitV)) ts :=
      ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
    match pcStep opW facts outD with
    | .elim res =>
      validateCrossPlanFlat (inD + ts.length) (insertTupEnv inD inE res)
        inLD inLE inLE_tgt outD facts pk k
    | .emit _ wrap =>
      validateCrossPlanFlat (inD + ts.length) (insertTupEnv inD inE (wrap (noneOptTup ts)))
        inLD inLE inLE_tgt (outD + ts.length) facts pk k
  | .node1 pk, .roAddr _ k | .node1 pk, .fnAddr _ k =>
    validateCrossPlanFlat (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 none outD⟩)
      inLD inLE inLE_tgt (outD + 1) facts pk k
  | .node1 pk, .load t _ k =>
    validateCrossPlanFlat (inD + 1) (inE.insert inD ⟨t, PVal.fresh t none outD⟩)
      inLD inLE inLE_tgt (outD + 1) facts pk k
  | .node1 pk, .store _ _ k => validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD facts pk k
  | .node1 pk, .call _ bs _ k _ | .node1 pk, .callTable _ bs _ _ k
  | .node1 pk, .callInd _ bs _ k =>
    validateCrossPlanFlat (inD + bs.length)
      (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
      inLD inLE inLE_tgt (outD + bs.length) facts pk k
  | .node2 pb pk, .stackalloc _ _ ts body k =>
    validateCrossPlanFlat (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 none outD⟩)
      1 (Trie.empty.insert 0 ⟨ts, ⟨⟨0, outD, []⟩, none⟩⟩)
      (Trie.empty.insert 0 ⟨ts, ⟨0, outD, []⟩⟩) (outD + 1) facts pb body &&
    validateCrossPlanFlat (inD + ts.length)
      (insertTupEnv inD inE (freshPVals ts (noneOptTup ts) outD))
      inLD inLE inLE_tgt (outD + ts.length) facts pk k
  | .node2 pt pe, .jnz c t e =>
    let cw := resolveEnvArg inD inE c (fun _ => .imm default)
    match resolveBool? facts cw with
    | some true => validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD facts pt t
    | some false => validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD facts pe e
    | none =>
      let info := pInfo cw
      validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD (pushFacts info.tf facts) pt t &&
      validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD (pushFacts info.ff facts) pe e
  | .jump tryInl, .jump (ts := ts) j args =>
    let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
    match resolveLabel inLD inLE ts j with
    | none => false
    | some jl =>
      if tryInl && inlineHeadOkFlat jl facts outD (toPVals rargs) then true
      else jl.target.baseD ≤ outD &&
        factsImpliedAtJump jl.target.baseD facts rargs jl.target.reqFacts
  | .leaf, .ret _ | .leaf, .exit _ _ | .leaf, .hlt => true
  | .group blkFacts blkInl pbs pk, .group (sig := sig) bs k =>
    (blkFacts.length == sig.length) &&
    (blkInl.length == sig.length) &&
    blkFactsScoped outD sig blkFacts &&
    (let lsNoInl := buildCrossTargetsFlat (V := UnitV) (rs := rs) outD blkFacts sig 0
     let inLD' := inLD + sig.length
     let inLENoInl_tgt := insertTupEnv inLD inLE_tgt (stripCrossTargets lsNoInl)
     let lsBody := attachCrossInlinesFlat inD inE inLD' inLENoInl_tgt blkInl bs lsNoInl
     let inLEBody := insertTupEnv inLD inLE lsBody
     validateCrossPlanFlatB inD inE inLD' inLEBody inLENoInl_tgt outD blkFacts pbs bs &&
     validateCrossPlanFlat inD inE inLD' inLEBody inLENoInl_tgt outD facts pk k)
  | _, _ => false

/-- Block-list companion of `validateCrossPlanFlat`. -/
def validateCrossPlanFlatB {rs : List Ty} (inD : Nat)
    (inE : Trie ((t : Ty) × PVal (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat UnitV rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (outD : Nat) (bfs : List (List BoolFact)) :
    CrossPlanB → {sig : List (List Ty)} → TBlocks rs sig → Bool
  | .nil, [], .nil => true
  | .cons pb pbs, ts :: _, .cons b bs =>
    let fs := bfs.headD []
    validateCrossPlanFlat (inD + ts.length)
      (insertTupEnv inD inE (freshPVals ts (noneOptTup ts) outD))
      inLD inLE inLE_tgt (outD + ts.length) fs pb b &&
    validateCrossPlanFlatB inD inE inLD inLE inLE_tgt outD bfs.tail pbs bs
  | _, _, _ => false
end

/-- Refinement target tracking label level `lvl` for `collectBadJumps`. -/
structure RefineTarget (ts : List Ty) where
  lvl : Nat
  baseD : Nat
  reqFacts : List BoolFact

/-- Build `RefineTarget` tuple indexed by label level starting at `lvl`. -/
def refineTargets (lvl next : Nat) (bfs : List (List BoolFact))
    (sig : List (List Ty)) : Tup RefineTarget sig :=
  List.casesOn (motive := fun s => Tup RefineTarget s) sig () fun _ sig' =>
    (⟨lvl, next, bfs.headD []⟩, refineTargets (lvl + 1) next bfs.tail sig')
termination_by structural sig

mutual
/-- Collect failing `reqFacts` subsets per label level `lvl` so `refineCrossPlan` can prune
excess truncated facts while keeping all valid dominating facts. -/
def collectBadJumps {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat UnitV rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (inLE_ref : Trie ((ts : List Ty) × RefineTarget ts))
    (outD : Nat) (facts : List BoolFact) (plan : CrossPlan) (tf : TFlat rs)
    (acc : Trie (List BoolFact)) : Trie (List BoolFact) :=
  CrossPlan.casesOn (motive_1 := fun _ => Trie (List BoolFact)) plan acc
    (fun pk =>
      TFlat.casesOn (motive_1 := fun _ => Trie (List BoolFact)) tf
        (fun {ts} op k =>
          let opW : Op (PVal (CTOptV UnitV)) ts :=
            ⟨op.code, resolveEnvArgs inD inE op.args (fun _ => .imm default)⟩
          PCStep.casesOn (pcStep opW facts outD)
            (fun res =>
              collectBadJumps (inD + ts.length) (insertTupEnv inD inE res)
                inLD inLE inLE_tgt inLE_ref outD facts pk k acc)
            (fun _ wrap =>
              collectBadJumps (inD + ts.length) (insertTupEnv inD inE (wrap (noneOptTup ts)))
                inLD inLE inLE_tgt inLE_ref (outD + ts.length) facts pk k acc))
        (fun _ k =>
          collectBadJumps (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 none outD⟩)
            inLD inLE inLE_tgt inLE_ref (outD + 1) facts pk k acc)
        (fun _ k =>
          collectBadJumps (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 none outD⟩)
            inLD inLE inLE_tgt inLE_ref (outD + 1) facts pk k acc)
        (fun t _ k =>
          collectBadJumps (inD + 1) (inE.insert inD ⟨t, PVal.fresh t none outD⟩)
            inLD inLE inLE_tgt inLE_ref (outD + 1) facts pk k acc)
        (fun _ _ k => collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref outD facts pk k acc)
        (fun _ _ bs _ k _ =>
          collectBadJumps (inD + bs.length)
            (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
            inLD inLE inLE_tgt inLE_ref (outD + bs.length) facts pk k acc)
        (fun _ _ bs _ _ k =>
          collectBadJumps (inD + bs.length)
            (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
            inLD inLE inLE_tgt inLE_ref (outD + bs.length) facts pk k acc)
        (fun _ _ bs _ k =>
          collectBadJumps (inD + bs.length)
            (insertTupEnv inD inE (freshPVals bs (noneOptTup bs) outD))
            inLD inLE inLE_tgt inLE_ref (outD + bs.length) facts pk k acc)
        (fun _ _ _ _ _ => acc) (fun _ _ _ => acc) (fun _ _ => acc)
        (fun _ => acc) (fun _ _ _ => acc) acc (fun _ _ => acc))
    (fun pt pe =>
      TFlat.casesOn (motive_1 := fun _ => Trie (List BoolFact)) tf
        (fun _ _ => acc) (fun _ _ => acc) (fun _ _ => acc) (fun _ _ _ => acc)
        (fun _ _ _ => acc) (fun _ _ _ _ _ _ => acc) (fun _ _ _ _ _ _ => acc)
        (fun _ _ _ _ _ => acc)
        (fun _ _ ts body k =>
          let acc1 := collectBadJumps (inD + 1) (inE.insert inD ⟨i64, PVal.fresh i64 none outD⟩)
            1 (Trie.empty.insert 0 ⟨ts, ⟨⟨0, outD, []⟩, none⟩⟩)
            (Trie.empty.insert 0 ⟨ts, ⟨0, outD, []⟩⟩)
            (Trie.empty.insert 0 ⟨ts, ⟨0, outD, []⟩⟩) (outD + 1) facts pt body acc
          collectBadJumps (inD + ts.length)
            (insertTupEnv inD inE (freshPVals ts (noneOptTup ts) outD))
            inLD inLE inLE_tgt inLE_ref (outD + ts.length) facts pe k acc1)
        (fun c t e =>
          let cw := resolveEnvArg inD inE c (fun _ => .imm default)
          Option.casesOn (resolveBool? facts cw)
            (let info := pInfo cw
             let acc1 := collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref
               outD (pushFacts info.tf facts) pt t acc
             collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref
               outD (pushFacts info.ff facts) pe e acc1)
            fun b => Bool.casesOn b
              (collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref outD facts pe e acc)
              (collectBadJumps inD inE inLD inLE inLE_tgt inLE_ref outD facts pt t acc))
        (fun _ _ => acc) (fun _ => acc) (fun _ _ _ => acc) acc (fun _ _ => acc))
    (fun tryInl =>
      TFlat.casesOn (motive_1 := fun _ => Trie (List BoolFact)) tf
        (fun _ _ => acc) (fun _ _ => acc) (fun _ _ => acc) (fun _ _ _ => acc)
        (fun _ _ _ => acc) (fun _ _ _ _ _ _ => acc) (fun _ _ _ _ _ _ => acc)
        (fun _ _ _ _ _ => acc) (fun _ _ _ _ _ => acc) (fun _ _ _ => acc)
        (fun {ts} j args =>
          let rargs := resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))
          Option.casesOn (resolveLabel inLD inLE ts j) acc fun jl =>
            Option.casesOn (resolveLabel inLD inLE_ref ts j) acc fun rl =>
              if tryInl && inlineHeadOkFlat jl facts outD (toPVals rargs) then acc
              else if jl.target.baseD ≤ outD &&
                  factsImpliedAtJump jl.target.baseD facts rargs jl.target.reqFacts then acc
              else
                let prev := (acc.find? rl.lvl).getD jl.target.reqFacts
                acc.insert rl.lvl
                  (prev.filter fun f => factImpliedAtJump jl.target.baseD facts rargs f))
        (fun _ => acc) (fun _ _ _ => acc) acc (fun _ _ => acc))
    (fun blkFacts blkInl pbs pk =>
      TFlat.casesOn (motive_1 := fun _ => Trie (List BoolFact)) tf
        (fun _ _ => acc) (fun _ _ => acc) (fun _ _ => acc) (fun _ _ _ => acc)
        (fun _ _ _ => acc) (fun _ _ _ _ _ _ => acc) (fun _ _ _ _ _ _ => acc)
        (fun _ _ _ _ _ => acc) (fun _ _ _ _ _ => acc) (fun _ _ _ => acc)
        (fun _ _ => acc) (fun _ => acc) (fun _ _ _ => acc) acc
        (fun {sig} bs k =>
          let lsNoInl := buildCrossTargetsFlat (V := UnitV) (rs := rs) outD blkFacts sig 0
          let inLD' := inLD + sig.length
          let inLENoInl_tgt := insertTupEnv inLD inLE_tgt (stripCrossTargets lsNoInl)
          let lsBody := attachCrossInlinesFlat inD inE inLD' inLENoInl_tgt blkInl bs lsNoInl
          let inLEBody := insertTupEnv inLD inLE lsBody
          let inLERef := insertTupEnv inLD inLE_ref (refineTargets inLD outD blkFacts sig)
          let acc1 := collectBadJumpsB inD inE inLD' inLEBody inLENoInl_tgt inLERef
            outD blkFacts pbs bs acc
          collectBadJumps inD inE inLD' inLEBody inLENoInl_tgt inLERef outD facts pk k acc1))
termination_by structural plan

/-- Block-list companion of `collectBadJumps`. -/
def collectBadJumpsB {rs : List Ty} (inD : Nat) (inE : Trie ((t : Ty) × PVal (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CrossLabelFlat UnitV rs ts))
    (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts))
    (inLE_ref : Trie ((ts : List Ty) × RefineTarget ts))
    (outD : Nat) (bfs : List (List BoolFact)) (planB : CrossPlanB) {sig : List (List Ty)}
    (bs : TBlocks rs sig) (acc : Trie (List BoolFact)) : Trie (List BoolFact) :=
  CrossPlanB.casesOn (motive_2 := fun _ => Trie (List BoolFact)) planB acc fun pb pbs =>
    TBlocks.casesOn (motive_2 := fun _ _ => Trie (List BoolFact)) bs acc fun {ts} {_} b rest =>
      let fs := bfs.headD []
      let acc1 := collectBadJumps (inD + ts.length)
        (insertTupEnv inD inE (freshPVals ts (noneOptTup ts) outD))
        inLD inLE inLE_tgt inLE_ref (outD + ts.length) fs pb b acc
      collectBadJumpsB inD inE inLD inLE inLE_tgt inLE_ref outD bfs.tail pbs rest acc1
termination_by structural planB
end

mutual
/-- Apply pruned `reqFacts` overrides across a `CrossPlan`. -/
def applyPrunes (nl : Nat) (prunes : Trie (List BoolFact)) (p : CrossPlan) : CrossPlan :=
  CrossPlan.casesOn (motive_1 := fun _ => CrossPlan) p .leaf
    (fun pk => .node1 (applyPrunes nl prunes pk))
    (fun pt pe => .node2 (applyPrunes nl prunes pt) (applyPrunes nl prunes pe))
    (fun b => .jump b)
    (fun blkFacts blkInl pbs pk =>
      let n := blkFacts.length
      let blkFacts' := (List.range n).zip blkFacts |>.map fun (i, fs) =>
        (prunes.find? (nl + i)).getD fs
      let nl' := nl + n
      .group blkFacts' blkInl (applyPrunesB nl' prunes pbs) (applyPrunes nl' prunes pk))
termination_by structural p

/-- Block-list companion of `applyPrunes`. -/
def applyPrunesB (nl : Nat) (prunes : Trie (List BoolFact)) (bs : CrossPlanB) : CrossPlanB :=
  CrossPlanB.casesOn (motive_2 := fun _ => CrossPlanB) bs .nil fun b rest =>
    .cons (applyPrunes nl prunes b) (applyPrunesB nl prunes rest)
termination_by structural bs
end

/-- Iteratively prune any facts evicted by `.take 24`/`48` until `validateCrossPlanFlat` passes. -/
def refineCrossPlan {rs : List Ty} (as : List Ty) (tf : TFlat rs) (r : Nat) (p : CrossPlan) :
    CrossPlan :=
  Nat.casesOn r p fun r' =>
    let inE := initEnv (fun {t} _ next => PVal.fresh t (some ()) next) as
    if validateCrossPlanFlat as.length inE 0 .empty .empty as.length [] p tf then p
    else
      let bad := collectBadJumps as.length inE 0 .empty .empty .empty as.length [] p tf .empty
      refineCrossPlan as tf r' (applyPrunes 0 bad p)
termination_by structural r

/-- Shared oracle entrypoint: build and refine a `CrossPlan` for `tf`. -/
def planCrossOpt (as : List Ty) {rs : List Ty} (tf : TFlat rs) : CrossPlan :=
  let p0 := buildCrossPlan 0 [] tf as.length
    (initEnv (fun {t} x next => PVal.fresh t x next) as) as.length []
  refineCrossPlan as tf 12 p0

/-! ### RLE `List Nat` serialization for precomputed `CrossPlan` oracles -/

/-- Encode `CmpOp` into `0..9`. -/
def encodeCmpOp (o : CmpOp) : Nat :=
  CmpOp.casesOn o 0 1 2 3 4 5 6 7 8 9

/-- Decode `CmpOp` from `0..9`. -/
def decodeCmpOp (n : Nat) : Option CmpOp :=
  if n == 0 then some .eq else if n == 1 then some .ne
  else if n == 2 then some .ult else if n == 3 then some .ule
  else if n == 4 then some .ugt else if n == 5 then some .uge
  else if n == 6 then some .slt else if n == 7 then some .sle
  else if n == 8 then some .sgt else if n == 9 then some .sge
  else none

/-- Encode `FKey (.bits w)` as `[0, idx]` or `[1, immNat]`. -/
def encodeFKeyBits (w : Nat) (k : FKey (.bits w)) : List Nat :=
  Arg.casesOn k (fun idx => [0, idx]) fun v => [1, v.toNat]

/-- Decode `FKey (.bits w)`. -/
def decodeFKeyBits (w : Nat) (xs : List Nat) : Option (FKey (.bits w) × List Nat) :=
  List.casesOn xs none fun tag r0 =>
    List.casesOn r0 none fun v rest =>
      if tag == 0 then some (.var v, rest)
      else if tag == 1 then some (.imm (BitVec.ofNat w v), rest)
      else none

/-- Encode `FKey .bool` as `[0, idx]` or `[1, 0/1]`. -/
def encodeFKeyBool (k : FKey .bool) : List Nat :=
  Arg.casesOn k (fun idx => [0, idx]) fun b => [1, if b then 1 else 0]

/-- Decode `FKey .bool`. -/
def decodeFKeyBool (xs : List Nat) : Option (FKey .bool × List Nat) :=
  List.casesOn xs none fun tag r0 =>
    List.casesOn r0 none fun v rest =>
      if tag == 0 then some (.var v, rest)
      else if tag == 1 then some (.imm (v != 0), rest)
      else none

/-- Encode `SymBits w`. -/
def encodeSymBits {w : Nat} (s : SymBits w) : List Nat :=
  SymBits.casesOn (motive := fun _ _ => List Nat) s (fun {w'} k => 0 :: encodeFKeyBits w' k)
    fun kind m _ _ src => 1 :: (ExtKind.casesOn kind 0 1) :: m :: encodeFKeyBits m src

/-- Decode `SymBits w`. -/
def decodeSymBits (w : Nat) (xs : List Nat) : Option (SymBits w × List Nat) :=
  List.casesOn xs none fun tag rest =>
    if tag == 0 then
      Option.casesOn (decodeFKeyBits w rest) none fun kr => some (.fkey kr.1, kr.2)
    else if tag == 1 then
      List.casesOn rest none fun k r1 =>
        List.casesOn r1 none fun m r2 =>
          let kind? := if k == 0 then some ExtKind.zext else if k == 1 then some .sext else none
          Option.casesOn kind? none fun kind =>
            if h : m ≤ w then
              Option.casesOn (decodeFKeyBits m r2) none fun sr =>
                some (.ext kind m w h sr.1, sr.2)
            else none
    else none

/-- Encode `BoolFact`. -/
def encodeBoolFact (f : BoolFact) : List Nat :=
  BoolFact.casesOn f
    (fun idx b => [0, idx, if b then 1 else 0])
    (fun o w l r => 2 :: encodeCmpOp o :: w :: encodeSymBits l ++ encodeSymBits r)
    (fun o l r => 1 :: encodeCmpOp o :: encodeFKeyBool l ++ encodeFKeyBool r)

/-- Decode `BoolFact`. -/
def decodeBoolFact (xs : List Nat) : Option (BoolFact × List Nat) :=
  List.casesOn xs none fun tag rest =>
    if tag == 0 then
      List.casesOn rest none fun idx r1 =>
        List.casesOn r1 none fun b r2 => some (.varEq idx (b != 0), r2)
    else if tag == 1 then
      List.casesOn rest none fun o r0 =>
        Option.casesOn (decodeCmpOp o) none fun op =>
          Option.casesOn (decodeFKeyBool r0) none fun lr =>
            Option.casesOn (decodeFKeyBool lr.2) none fun rr =>
              some (.cmpBool op lr.1 rr.1, rr.2)
    else if tag == 2 then
      List.casesOn rest none fun o r0 =>
        List.casesOn r0 none fun w r1 =>
          Option.casesOn (decodeCmpOp o) none fun op =>
            Option.casesOn (decodeSymBits w r1) none fun lr =>
              Option.casesOn (decodeSymBits w lr.2) none fun rr =>
                some (.cmpBits op w lr.1 rr.1, rr.2)
    else none

/-- Decode `n` elements from a `List Nat` using `elem`. -/
def decNatList {α : Type} (elem : List Nat → Option (α × List Nat))
    (n : Nat) (xs : List Nat) : Option (List α × List Nat) :=
  Nat.casesOn n (some ([], xs)) fun n' =>
    Option.casesOn (elem xs) none fun xr =>
      Option.casesOn (decNatList elem n' xr.2) none fun rr => some (xr.1 :: rr.1, rr.2)
termination_by structural n

/-- Encode `List BoolFact` prefixed by length. -/
def encodeBoolFacts (fs : List BoolFact) : List Nat :=
  fs.length :: fs.flatMap encodeBoolFact

/-- Decode length-prefixed `List BoolFact`. -/
def decodeBoolFacts (xs : List Nat) : Option (List BoolFact × List Nat) :=
  List.casesOn xs none fun n rest => decNatList decodeBoolFact n rest

/-- Encode `List (List BoolFact)` prefixed by length. -/
def encodeBlkFacts (fss : List (List BoolFact)) : List Nat :=
  fss.length :: fss.flatMap encodeBoolFacts

/-- Decode length-prefixed `List (List BoolFact)`. -/
def decodeBlkFacts (xs : List Nat) : Option (List (List BoolFact) × List Nat) :=
  List.casesOn xs none fun n rest => decNatList decodeBoolFacts n rest

/-- Encode `List Bool` prefixed by length. -/
def encodeBools (bs : List Bool) : List Nat :=
  bs.length :: bs.map fun b => if b then 1 else 0

/-- Decode length-prefixed `List Bool`. -/
def decodeBools (xs : List Nat) : Option (List Bool × List Nat) :=
  List.casesOn xs none fun n rest =>
    decNatList (fun ys => List.casesOn ys none fun b r => some (b != 0, r)) n rest

/-- Count consecutive `.node1` wrappers. -/
def peelNode1 (acc : Nat) (p : CrossPlan) : Nat × CrossPlan :=
  CrossPlan.casesOn (motive_1 := fun _ => Nat × CrossPlan) p (acc, .leaf)
    (fun k => peelNode1 (acc + 1) k)
    (fun t e => (acc, .node2 t e)) (fun b => (acc, .jump b))
    (fun bfs inls bs k => (acc, .group bfs inls bs k))
termination_by structural p

/-- Wrap `n` `.node1` constructors around `p`. -/
def wrapNode1 (n : Nat) (p : CrossPlan) : CrossPlan :=
  Nat.casesOn n p fun n' => wrapNode1 n' (.node1 p)
termination_by structural n

mutual
/-- Structurally recursive RLE encoder carrying pending consecutive `.node1` count `run`. -/
def encodeCrossPlanRun (run : Nat) (p : CrossPlan) : List Nat :=
  let emit (rest : List Nat) : List Nat := if run == 0 then rest else (run + 4) :: rest
  CrossPlan.casesOn (motive_1 := fun _ => List Nat) p
    (emit [0])
    (fun k => encodeCrossPlanRun (run + 1) k)
    (fun t e => emit (3 :: encodeCrossPlanRun 0 t ++ encodeCrossPlanRun 0 e))
    (fun b => emit (if b then [2] else [1]))
    (fun bfs inls bs k =>
      emit (4 :: encodeBlkFacts bfs ++ encodeBools inls ++ encodeCrossPlanB bs ++
        encodeCrossPlanRun 0 k))
termination_by structural p

/-- RLE-encode `CrossPlanB` into a compact `List Nat`. -/
def encodeCrossPlanB (bs : CrossPlanB) : List Nat :=
  CrossPlanB.casesOn (motive_2 := fun _ => List Nat) bs [0] fun b rest =>
    1 :: encodeCrossPlanRun 0 b ++ encodeCrossPlanB rest
termination_by structural bs
end

/-- RLE-encode `CrossPlan` into a compact `List Nat`. -/
def encodeCrossPlan (p : CrossPlan) : List Nat :=
  encodeCrossPlanRun 0 p

mutual
/-- Decode RLE-encoded `CrossPlan` with fuel `fuel`. -/
def decodeCrossPlan (fuel : Nat) (xs : List Nat) : Option (CrossPlan × List Nat) :=
  Nat.casesOn fuel none fun fuel' =>
    List.casesOn xs none fun t rest =>
      if t == 0 then some (.leaf, rest)
      else if t == 1 then some (.jump false, rest)
      else if t == 2 then some (.jump true, rest)
      else if t == 3 then
        Option.casesOn (decodeCrossPlan fuel' rest) none fun pr1 =>
          Option.casesOn (decodeCrossPlan fuel' pr1.2) none fun pr2 =>
            some (.node2 pr1.1 pr2.1, pr2.2)
      else if t == 4 then
        Option.casesOn (decodeBlkFacts rest) none fun br1 =>
          Option.casesOn (decodeBools br1.2) none fun br2 =>
            Option.casesOn (decodeCrossPlanB fuel' br2.2) none fun br3 =>
              Option.casesOn (decodeCrossPlan fuel' br3.2) none fun br4 =>
                some (.group br1.1 br2.1 br3.1 br4.1, br4.2)
      else
        Option.casesOn (decodeCrossPlan fuel' rest) none fun pr =>
          some (wrapNode1 (t - 4) pr.1, pr.2)
termination_by structural fuel

/-- Decode RLE-encoded `CrossPlanB` with fuel `fuel`. -/
def decodeCrossPlanB (fuel : Nat) (xs : List Nat) : Option (CrossPlanB × List Nat) :=
  Nat.casesOn fuel none fun fuel' =>
    List.casesOn xs none fun t rest =>
      if t == 0 then some (.nil, rest)
      else if t == 1 then
        Option.casesOn (decodeCrossPlan fuel' rest) none fun br1 =>
          Option.casesOn (decodeCrossPlanB fuel' br1.2) none fun br2 =>
            some (.cons br1.1 br2.1, br2.2)
      else none
termination_by structural fuel
end

/-- Encode `List Nat` into 7-bit little-endian varint bytes (`< 256`). -/
def packVarint7 (xs : List Nat) : List Nat :=
  let rec pushVar (fuel v : Nat) (acc : List Nat) : List Nat :=
    Nat.casesOn fuel acc fun f =>
      if v < 128 then v :: acc else (128 + v % 128) :: pushVar f (v / 128) acc
  List.casesOn xs [] fun x rest => pushVar 16 x (packVarint7 rest)
termination_by structural xs

/-- Pack `< 256` bytes 7-at-a-time into 56-bit `Nat` words (`< 2^56`). -/
def packWords7 (xs : List Nat) : List Nat :=
  let tailWord (_ : Unit) : List Nat := [xs.foldr (fun b acc => acc * 256 + b) 0]
  List.casesOn xs [] fun b0 r1 =>
    List.casesOn r1 (tailWord ()) fun b1 r2 =>
      List.casesOn r2 (tailWord ()) fun b2 r3 =>
        List.casesOn r3 (tailWord ()) fun b3 r4 =>
          List.casesOn r4 (tailWord ()) fun b4 r5 =>
            List.casesOn r5 (tailWord ()) fun b5 r6 =>
              List.casesOn r6 (tailWord ()) fun b6 rest =>
                let w :=
                  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * b6)))))
                w :: packWords7 rest
termination_by structural xs

/-- Compress RLE `List Nat` as `[nBytes] ++ packWords7 (packVarint7 xs)`. -/
def packCrossBytes (xs : List Nat) : List Nat :=
  let bytes := packVarint7 xs
  bytes.length :: packWords7 bytes

/-- Unpack `rem` bytes from 7-byte little-endian `Nat` words. -/
def unpackWords7 (rem : Nat) (ws : List Nat) : List Nat :=
  let rec takeBytes (k x : Nat) : List Nat :=
    Nat.casesOn k [] fun k' => (x % 256) :: takeBytes k' (x / 256)
  if rem == 0 then []
  else
    List.casesOn ws [] fun w rest =>
      if rem ≤ 7 then takeBytes rem w
      else
        let b0 := w % 256; let w1 := w / 256
        let b1 := w1 % 256; let w2 := w1 / 256
        let b2 := w2 % 256; let w3 := w2 / 256
        let b3 := w3 % 256; let w4 := w3 / 256
        let b4 := w4 % 256; let w5 := w4 / 256
        let b5 := w5 % 256; let w6 := w5 / 256
        let b6 := w6 % 256
        b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: unpackWords7 (rem - 7) rest
termination_by structural ws

/-- Decode 7-bit little-endian varint bytes back into `List Nat`. -/
def unpackVarint7Aux (fuel shift acc : Nat) (xs : List Nat) : List Nat :=
  List.casesOn xs [] fun b bs =>
    Nat.casesOn fuel (acc :: unpackVarint7Aux 16 1 0 bs) fun f =>
      if b < 128 then (acc + b * shift) :: unpackVarint7Aux 16 1 0 bs
      else unpackVarint7Aux f (shift * 128) (acc + (b - 128) * shift) bs
termination_by structural xs

/-- Unpack `[nBytes] ++ words` produced by `packCrossBytes`. -/
def unpackCrossData (xs : List Nat) : List Nat :=
  List.casesOn xs [] fun nBytes ws => unpackVarint7Aux 16 1 0 (unpackWords7 nBytes ws)

/-- Encode `(p1, p2)` and optional `(p3, p4)` into unpacked `Hints.crossData`. -/
def encodeCrossPlans (p1 p2 : CrossPlan) (p34? : Option (CrossPlan × CrossPlan) := none) :
    List Nat :=
  Option.casesOn p34?
    (2 :: (encodeCrossPlan p1 ++ encodeCrossPlan p2))
    fun p34 =>
      4 :: (encodeCrossPlan p1 ++ encodeCrossPlan p2 ++
        encodeCrossPlan p34.1 ++ encodeCrossPlan p34.2)

/-- Decode raw unpacked `[2 | 4, ...]` stream into `(p1, p2, p34?)`. -/
def decodeCrossPlansRaw (xs : List Nat) :
    Option (CrossPlan × CrossPlan × Option (CrossPlan × CrossPlan)) :=
  List.casesOn xs none fun tag rest =>
    let fuel := rest.length
    if tag == 2 then
      Option.casesOn (decodeCrossPlan fuel rest) none fun r1 =>
        Option.casesOn (decodeCrossPlan fuel r1.2) none fun r2 =>
          if r2.2.isEmpty then some (r1.1, r2.1, none) else none
    else if tag == 4 then
      Option.casesOn (decodeCrossPlan fuel rest) none fun r1 =>
        Option.casesOn (decodeCrossPlan fuel r1.2) none fun r2 =>
          Option.casesOn (decodeCrossPlan fuel r2.2) none fun r3 =>
            Option.casesOn (decodeCrossPlan fuel r3.2) none fun r4 =>
              if r4.2.isEmpty then some (r1.1, r2.1, some (r3.1, r4.1)) else none
    else none

/-- Decode `Hints.crossData` (raw `2`/`4` or packed `6` tag) into `(p1, p2, p34?)`. -/
def decodeCrossPlans (xs : List Nat) :
    Option (CrossPlan × CrossPlan × Option (CrossPlan × CrossPlan)) :=
  List.casesOn xs none fun tag rest =>
    if tag == 6 then decodeCrossPlansRaw (unpackCrossData rest)
    else decodeCrossPlansRaw (tag :: rest)

end CondThreadOpt

open CondThreadOpt in
/-- Apply a precomputed `CrossPlan` to a closed `Func` if it passes linear `validateCrossPlan`. -/
def Func.crossWithPlan {as rs : List Ty} (plan : CrossPlan) (f : Func as rs) : Func as rs :=
  if validateCrossPlan as.length [] plan
      (f (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs)
        (freshOptPVals as (Tup.units as) 0)) then
    fun V L xs =>
      rewriteCrossPlan as.length [] plan
        (f (PVal (CTOptV V)) (CrossLabel V L rs) (freshOptPVals as xs 0))
  else
    f

open CondThreadOpt in
/-- Single `O(N)` pass of cross-block path-fact propagation and guard-head jump threading. -/
def Func.crossOptOnce {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  Func.crossWithPlan (planCrossOpt as tf) (denoteFunc tf)

open CondThreadOpt in
/-- Dominating path-fact and known-condition elimination on a closed function `Func`, with
two-sweep cross-block path-fact propagation and guard-head jump threading when `.group`s exist. -/
def Func.pathCondOpt {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  if tflatHasGroup tf then
    Func.crossOptOnce (Func.crossOptOnce (denoteFunc tf))
  else
    Func.pathCondOptCore f

attribute [irreducible] Func.pathCondOpt

open CondThreadOpt in
/-- `Func.pathCondOpt` parameterized by optional precomputed `CrossPlan` pair `(p1, p2)`.
When `plans? = none`, reduces definitionally to `Func.pathCondOpt f`. -/
def Func.pathCondOptWith (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  match plans? with
  | none => Func.pathCondOpt f
  | some (p1, p2) =>
    let tf := reifyFunc f
    if tflatHasGroup tf then
      let f1 : Func as rs := Func.crossWithPlan p1 (denoteFunc (as := as) tf)
      Func.crossWithPlan p2 (denoteFunc (as := as) (reifyFunc f1))
    else
      Func.pathCondOptCore f

attribute [irreducible] Func.pathCondOptWith

end LeanQbe.T
