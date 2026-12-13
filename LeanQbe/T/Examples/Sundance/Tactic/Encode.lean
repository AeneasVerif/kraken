/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.Form
public import LeanQbe.T.Examples.Sundance.Ref.Wire

/-!
# Encoder of reified goals into `CPC1` problems (`Sundance/Tactic/Encode.lean`)

`encode g` turns the reified goal DAG `g` of a `by sundance` goal into a Sundance
`SundanceProb`; `EncodeSound.lean` proves that it is satisfiable whenever `g.Holds c`.
The encoder runs inside the kernel's final reflection check, so it is a single structural pass
over `g.nodes` with `RArray` lookups of the sort hints `g.srts` and no searches. It checks the
facts soundness needs (children before parents, children sorts, arities, nodes `0`/`1` are
`tt`/`ff`, declared `BitVec` widths, every table fits `u32` ids) and fails with `none` otherwise.

Kernel evaluation is lazy and does not share the results of evaluating a term, so every step costs
`O(log n)` only if the state stays small and evaluated:
* tables are reversed lists (`Array.push` and `Array.size` are linear in the kernel), turned into
  arrays once at the end, with their lengths kept as counters;
* every operation pattern-matches its state (so the state is evaluated at each step instead of
  building chains of projections);
* counters are re-bound to numerals at each update (`withNat`), so they never become long chains
  of additions (whose evaluation the kernel would repeat and compare structurally).

Layout, following the conventions of the SMT-LIB2 front end (`sundance_frontend_bytes`):
* sorts `0 = Bool`, `1 = Int`, `2 = Real`, then uninterpreted sort `j` at id `j + 3` for every
  `j` below `Goal.nU`, followed by `BitVec` width `g.bvWidths[i]` at id `Goal.nU + 3 + i`;
* nodes `0 = true`, `1 = false`, then one literal node per `mulLit` node of `g` (in order), then
  one node per node `k ≥ 2` of `g`, at id `Goal.nid L k = k + L` (`L` the number of `mulLit`
  nodes);
* symbol `f` is function `f` of `g.funs` (argument sort ids in the pool), followed by one
  nullary symbol per `atom` node; constants are `symRef` nodes and applications `symApp` nodes
  (pool segment `[f, arg₁, …, argₖ]`);
* `ite s c a b` is the pooled node `ite` with pool segment `[c, a, b]`;
* `iff` and equality are `eq`, `imp` is `implies`, `neg` is `intNegOp`, `mulLit z a` is
  `intMul` of its literal node and `a`; integer literals are `intPos`/`intNeg` with
  little-endian `u64` limbs of the magnitude (no limbs for `0`); `BitVec w` literals are `bvLit`
  with `ceil(w / 64)` canonical little-endian `u64` limbs of `val % 2 ^ w`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Sundance.Ref

/-- First index of `w` in `bvs`, if present. -/
@[expose] public def bvIdx? (w : Nat) : List Nat → Option Nat
  | [] => none
  | w' :: ws => if w' = w then some 0 else (bvIdx? w ws).map (· + 1)

/-- `CPC1` sort id of a goal sort, if declared in `(nU, bvs)`. -/
@[expose] public def Srt.sid? (nU : Nat) (bvs : List Nat := []) : Srt → Option Nat
  | .bool => some 0
  | .int => some 1
  | .usort j => if j < nU then some (j + 3) else none
  | .bv w => (bvIdx? w bvs).map (nU + 3 + ·)
  | .dt j => if j < nU then some (j + 3) else none

/-- `CPC1` sort id of a goal sort (totalized on declared sorts). -/
@[expose] public def Srt.sid (nU : Nat := 0) (bvs : List Nat := []) : Srt → Nat
  | .bool => 0
  | .int => 1
  | .usort j => j + 3
  | .bv w => nU + 3 + (bvIdx? w bvs).getD 0
  | .dt j => j + 3

/-- Number of uninterpreted sorts that must be declared for `s` to resolve. -/
@[expose] public def Srt.need : Srt → Nat
  | .usort j | .dt j => j + 1
  | _ => 0

/-- Number of uninterpreted sorts that must be declared for all sorts of `sig` to resolve. -/
@[expose] public def FnSig.need (sig : FnSig) : Nat :=
  sig.args.foldr (fun s n => max s.need n) sig.ret.need

/-- Whether any `.bv w` sort of `s` is declared in `bvs`. -/
@[expose] public def Srt.bvOk (bvs : List Nat) : Srt → Bool
  | .bv w => (bvIdx? w bvs).isSome
  | _ => true

/-- Whether all `.bv w` sorts of `sig` are declared in `bvs`. -/
@[expose] public def FnSig.bvOk (bvs : List Nat) (sig : FnSig) : Bool :=
  sig.ret.bvOk bvs && sig.args.all (Srt.bvOk bvs)

/-- Whether all `.bv w` sorts of `a` are declared in `bvs`. -/
@[expose] public def srtsBvOk (bvs : List Nat) : Lean.RArray Srt → Bool
  | .leaf s => s.bvOk bvs
  | .branch _ l r => srtsBvOk bvs l && srtsBvOk bvs r

/-- What a Sundance symbol stands for: function `f` of the goal, the atom node `k`, a bound
variable, the quantifier `(all, ss, b)` as a function of the enclosing bound variables, or the
Skolem function of its `i`-th binder. -/
public inductive SymSrc where
  | fn (f : Nat)
  | atom (k : Nat)
  | bvar
  | qf (funs : List FnSig) (all : Bool) (ss : List Srt) (b : QTerm)
  | sk (funs : List FnSig) (all : Bool) (ss : List Srt) (b : QTerm) (i : Nat)

/-- An entry of the encoder's symbol table. -/
public structure SymEntry where
  src : SymSrc
  sig : FnSig
  symRec : SymRec

/-- Encoder state: the growing problem sections as reversed lists with their lengths, the number
`nU` of declared uninterpreted sorts, the declared `BitVec` widths `bvs`, and the constants `mls`
of the remaining `mulLit` nodes, whose literal nodes start at `mi`. -/
public structure EncState where
  symsR : List SymEntry
  nSyms : Nat
  nodesR : List NodeRec
  nNodes : Nat
  poolR : List UInt32
  nPool : Nat
  litsR : List UInt64
  nLits : Nat
  nU : Nat
  bvs : List Nat
  mls : List Int
  mi : Nat

/-- The symbol table of `st`. -/
@[expose] public def EncState.syms (st : EncState) : Array SymEntry := st.symsR.reverse.toArray

/-- The node table of `st`. -/
@[expose] public def EncState.nodes (st : EncState) : Array NodeRec := st.nodesR.reverse.toArray

/-- The pool of `st`. -/
@[expose] public def EncState.pool (st : EncState) : Array UInt32 := st.poolR.reverse.toArray

/-- The literal table of `st`. -/
@[expose] public def EncState.lits (st : EncState) : Array UInt64 := st.litsR.reverse.toArray

/-- `f n`, with `n` evaluated to a numeral first when the kernel evaluates it. -/
@[expose] public def withNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

/-- Bound on all table sizes, so that every id fits in a `u32`. -/
@[expose] public def sizeBound : Nat := 2 ^ 31

/-- A node record of operator `op` and sort `s`. -/
@[expose] public def mkNodeRec (op : NodeOp) (ar : ArityCode) (a0 a1 : Nat) (s : Srt)
    (nU : Nat := 0) (bvs : List Nat := []) : NodeRec :=
  { a0 := UInt32.ofNat a0, a1 := UInt32.ofNat a1, op := op.toUInt16, ar,
    sortId := UInt32.ofNat (s.sid nU bvs) }

/-- Append node `r`. -/
@[expose] public def EncState.push : EncState → NodeRec → Option EncState
  | ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩, r =>
    withNat (nn + 1) fun nn =>
      if nn < sizeBound then some ⟨sy, nsy, r :: ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩ else none

/-- Register a symbol standing for `src` at signature `sig` (appending its argument sorts to the
pool); its id is `st.nSyms`. -/
@[expose] public def EncState.addSym : EncState → SymSrc → FnSig → Option EncState
  | ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩, src, sig =>
    let r : SymRec :=
      { self := UInt32.ofNat nsy, kind := .funSym,
        arity := UInt32.ofNat sig.args.length, retSort := UInt32.ofNat (sig.ret.sid nU bvs),
        argPoolOff := UInt32.ofNat np }
    withNat (nsy + 1) fun nsy' => withNat (np + sig.args.length) fun np' =>
      if nsy' < sizeBound ∧ np' < sizeBound then
        some ⟨{ src, sig, symRec := r } :: sy, nsy', ns, nn,
          sig.args.foldl (fun po s => UInt32.ofNat (s.sid nU bvs) :: po) po, np', li, nl, nU, bvs,
          mls, mi⟩
      else none

/-- Little-endian `u64` limbs of `n`, if it has at most `fuel` limbs. -/
@[expose] public def limbsOf : Nat → Nat → Option (List UInt64)
  | 0, n => if n = 0 then some [] else none
  | fuel + 1, n =>
    if n = 0 then some [] else (limbsOf fuel (n / 2 ^ 64)).map (UInt64.ofNat (n % 2 ^ 64) :: ·)

/-- Maximal number of limbs of an encoded integer literal. -/
@[expose] public def maxLimbs : Nat := 16

/-- Maximal number of limbs of an encoded bitvector literal (up to 4096 bits). -/
@[expose] public def maxBvLimbs : Nat := 64

/-- Append the integer literal node `z`. -/
@[expose] public def EncState.pushLit : EncState → Int → Option EncState
  | ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩, z =>
    match limbsOf maxLimbs z.natAbs with
    | some ls =>
      withNat (nl + ls.length) fun nl' =>
        if nl' < sizeBound then
          EncState.push
            ⟨sy, nsy, ns, nn, po, np, ls.foldl (fun li l => l :: li) li, nl', nU, bvs, mls, mi⟩
            (mkNodeRec (if z < 0 then .intNeg else .intPos) .literal nl ls.length .int nU bvs)
        else none
    | none => none

/-- Append the canonical `BitVec w` literal node `val` (`ceil(w / 64)` `u64` limbs of
`val % 2 ^ w`). -/
@[expose] public def EncState.pushBvLit : EncState → Nat → Nat → Option EncState
  | ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩, w, val =>
    let cnt := (w + 63) / 64
    if 0 < w ∧ cnt ≤ maxBvLimbs then
      let ls := fixedLimbsLE cnt (val % 2 ^ w)
      withNat (nl + cnt) fun nl' =>
        if nl' < sizeBound then
          EncState.push
            ⟨sy, nsy, ns, nn, po, np, ls.foldl (fun li l => l :: li) li, nl', nU, bvs, mls, mi⟩
            (mkNodeRec .bvLit .literal nl cnt (.bv w) nU bvs)
        else none
    else none

/-- Append the application of symbol `m` to the nodes `ids` (pool segment `[m, ids…]`). -/
@[expose] public def EncState.pushApp : EncState → Nat → List Nat → Srt → Option EncState
  | ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩, m, ids, s =>
    withNat (np + (ids.length + 1)) fun np' =>
      if np' < sizeBound then
        EncState.push
          ⟨sy, nsy, ns, nn, ids.foldl (fun po i => UInt32.ofNat i :: po) (UInt32.ofNat m :: po),
            np', li, nl, nU, bvs, mls, mi⟩
          (mkNodeRec .symApp .symApp np (ids.length + 1) s nU bvs)
      else none

/-- Append the pooled node `op` with children `ids` (pool segment `[ids…]`). -/
@[expose] public def EncState.pushPooled : EncState → NodeOp → List Nat → Srt → Option EncState
  | ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi⟩, op, ids, s =>
    withNat (np + ids.length) fun np' =>
      if np' < sizeBound then
        EncState.push
          ⟨sy, nsy, ns, nn, ids.foldl (fun po i => UInt32.ofNat i :: po) po, np', li, nl, nU, bvs,
            mls, mi⟩
          (mkNodeRec op .pooled np ids.length s nU bvs)
      else none

/-- Append a unary node. -/
@[expose] public def EncState.push1 (st : EncState) (op : NodeOp) (a : Nat) (s : Srt) :
    Option EncState :=
  st.push (mkNodeRec op .inline1 a 0 s st.nU st.bvs)

/-- Append a binary node. -/
@[expose] public def EncState.push2 (st : EncState) (op : NodeOp) (a b : Nat) (s : Srt) :
    Option EncState :=
  st.push (mkNodeRec op .inline2 a b s st.nU st.bvs)

/-- Sundance node of goal node `k`, with `L` literal nodes for `mulLit` after nodes `0`/`1`. -/
@[expose] public def Goal.nid (L k : Nat) : Nat :=
  if k < 2 then k else k + L

/-- Node `a` is a child of node `k` of sort `s`. -/
@[expose] public def Goal.child (g : Goal) (k : Nat) (s : Srt) (a : Nat) : Bool :=
  a < k && decide (g.srts.get a = s)

/-- The nodes `args` are children of node `k` of sorts `ss`. -/
@[expose] public def Goal.children (g : Goal) (k : Nat) : List Srt → List Nat → Bool
  | [], [] => true
  | s :: ss, a :: as => g.child k s a && g.children k ss as
  | _, _ => false

/-- Encode a unary `sa → sr` node `k`. -/
@[expose] public def encUn (g : Goal) (L : Nat) (st : EncState) (k : Nat) (op : NodeOp)
    (sa sr : Srt) (a : Nat) : Option EncState :=
  if g.srts.get k = sr ∧ g.child k sa a = true then st.push1 op (Goal.nid L a) sr else none

/-- Encode a binary `sa → sb → sr` node `k`. -/
@[expose] public def encBin (g : Goal) (L : Nat) (st : EncState) (k : Nat) (op : NodeOp)
    (sa sb sr : Srt) (a b : Nat) : Option EncState :=
  if g.srts.get k = sr ∧ g.child k sa a = true ∧ g.child k sb b = true then
    st.push2 op (Goal.nid L a) (Goal.nid L b) sr
  else none

/-- Encode a unary `BitVec w → BitVec w` node `k`. -/
@[expose] public def encBvUn (g : Goal) (L : Nat) (st : EncState) (k : Nat) (op : NodeOp)
    (w a : Nat) : Option EncState :=
  encUn g L st k op (.bv w) (.bv w) a

/-- Encode a homogeneous binary `BitVec w → BitVec w → BitVec w` node `k`. -/
@[expose] public def encBvBin (g : Goal) (L : Nat) (st : EncState) (k : Nat) (op : NodeOp)
    (w a b : Nat) : Option EncState :=
  encBin g L st k op (.bv w) (.bv w) (.bv w) a b

/-- Encode a binary `BitVec w → BitVec w → Prop` comparison node `k`. -/
@[expose] public def encBvCmp (g : Goal) (L : Nat) (st : EncState) (k : Nat) (op : NodeOp)
    (w a b : Nat) : Option EncState :=
  encBin g L st k op (.bv w) (.bv w) .bool a b

/-- Encode an atom-like node `k` of sort `s` (fresh nullary symbol + `symRef`). -/
@[expose] public def encAtom (g : Goal) (st : EncState) (k : Nat) (s : Srt) : Option EncState :=
  if g.srts.get k = s then
    match st.addSym (.atom k) ⟨[], s⟩ with
    | some st' => st'.push (mkNodeRec .symRef .symRef st.nSyms 0 s st.nU st.bvs)
    | none => none
  else none

/-- Encode node `k` (`k ≥ 2`) of `g`, carrying operation `n`. -/
@[expose] public def encNode (g : Goal) (L : Nat) (st : EncState) (k : Nat) : Node → Option EncState
  | .atom s => encAtom g st k s
  | .app f args =>
    match g.funs[f]? with
    | some sig =>
      if g.srts.get k = sig.ret ∧ g.children k sig.args args = true then
        match args with
        | [] => st.push (mkNodeRec .symRef .symRef f 0 sig.ret st.nU st.bvs)
        | _ :: _ => st.pushApp f (args.map (Goal.nid L)) sig.ret
      else none
    | none => none
  | .tt | .ff => none
  | .not a => encUn g L st k .not .bool .bool a
  | .and a b => encBin g L st k .and .bool .bool .bool a b
  | .or a b => encBin g L st k .or .bool .bool .bool a b
  | .imp a b => encBin g L st k .implies .bool .bool .bool a b
  | .iff a b => encBin g L st k .eq .bool .bool .bool a b
  | .eq s a b => encBin g L st k .eq s s .bool a b
  | .intLit z => if g.srts.get k = .int then st.pushLit z else none
  | .add a b => encBin g L st k .intAdd .int .int .int a b
  | .sub a b => encBin g L st k .intSub .int .int .int a b
  | .neg a => encUn g L st k .intNegOp .int .int a
  | .mulLit z a =>
    match st with
    | ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, z' :: mls, mi⟩ =>
      if z' = z ∧ g.srts.get k = .int ∧ g.child k .int a = true then
        withNat (mi + 1) fun mi' =>
          EncState.push2 ⟨sy, nsy, ns, nn, po, np, li, nl, nU, bvs, mls, mi'⟩ .intMul mi
            (Goal.nid L a) .int
      else none
    | ⟨_, _, _, _, _, _, _, _, _, _, [], _⟩ => none
  | .le a b => encBin g L st k .intLe .int .int .bool a b
  | .lt a b => encBin g L st k .intLt .int .int .bool a b
  | .bvLit w val => if g.srts.get k = .bv w then st.pushBvLit w val else none
  | .bvnot w a => encBvUn g L st k .bvnot w a
  | .bvneg w a => encBvUn g L st k .bvneg w a
  | .bvand w a b => encBvBin g L st k .bvand w a b
  | .bvor w a b => encBvBin g L st k .bvor w a b
  | .bvxor w a b => encBvBin g L st k .bvxor w a b
  | .bvadd w a b => encBvBin g L st k .bvadd w a b
  | .bvsub w a b => encBvBin g L st k .bvsub w a b
  | .bvmul w a b => encBvBin g L st k .bvmul w a b
  | .bvudiv w a b => encBvBin g L st k .bvudiv w a b
  | .bvurem w a b => encBvBin g L st k .bvurem w a b
  | .bvsdiv w a b => encBvBin g L st k .bvsdiv w a b
  | .bvsrem w a b => encBvBin g L st k .bvsrem w a b
  | .bvsmod w a b => encBvBin g L st k .bvsmod w a b
  | .bvshl w a b => encBvBin g L st k .bvshl w a b
  | .bvlshr w a b => encBvBin g L st k .bvlshr w a b
  | .bvashr w a b => encBvBin g L st k .bvashr w a b
  | .bvconcat w₁ w₂ a b => encBin g L st k .bvconcat (.bv w₁) (.bv w₂) (.bv (w₁ + w₂)) a b
  | .bvult w a b => encBvCmp g L st k .bvult w a b
  | .bvule w a b => encBvCmp g L st k .bvule w a b
  | .bvslt w a b => encBvCmp g L st k .bvslt w a b
  | .bvsle w a b => encBvCmp g L st k .bvsle w a b
  | .ite s p a b =>
    if g.srts.get k = s ∧ g.child k .bool p = true ∧ g.child k s a = true ∧
        g.child k s b = true then
      st.pushPooled .ite [Goal.nid L p, Goal.nid L a, Goal.nid L b] s
    else none
  | .qall _ _ _ _ | .qex _ _ _ _ => encAtom g st k .bool

/-- Encode the nodes `ns`, the first of which is node `k` of `g`; returns the final state and the
index after the last node. -/
@[expose] public def encNodes (g : Goal) (L : Nat) (st : EncState) (k : Nat) :
    List Node → Option (EncState × Nat)
  | [] => some (st, k)
  | n :: ns =>
    match encNode g L st k n with
    | some st => encNodes g L st (k + 1) ns
    | none => none

/-- Constants of the `mulLit` nodes of `ns`, in order. -/
@[expose] public def mulLits : List Node → List Int
  | [] => []
  | .mulLit z _ :: ns => z :: mulLits ns
  | _ :: ns => mulLits ns

/-- Register the functions `sigs` as symbols `f, f + 1, …`. -/
@[expose] public def EncState.addFuns (st : EncState) (f : Nat) : List FnSig → Option EncState
  | [] => some st
  | sig :: sigs =>
    match st.addSym (.fn f) sig with
    | some st => st.addFuns (f + 1) sigs
    | none => none

/-- Append the literal nodes `zs`. -/
@[expose] public def EncState.addLits (st : EncState) : List Int → Option EncState
  | [] => some st
  | z :: zs =>
    match st.pushLit z with
    | some st => st.addLits zs
    | none => none

/-- The nodes `true` and `false` that start every node table. -/
@[expose] public def initNodes : List NodeRec :=
  [mkNodeRec .boolTrue .inline0 0 0 .bool, mkNodeRec .boolFalse .inline0 0 0 .bool]

/-- Initial state: `nU` uninterpreted sorts, `bvs` `BitVec` widths, the functions `funs`, the
nodes `true` and `false`, and the literal nodes of the `mulLit` constants `mls`. -/
@[expose] public def EncState.start (nU : Nat) (funs : List FnSig) (mls : List Int)
    (bvs : List Nat := []) : Option EncState :=
  match (EncState.mk [] 0 initNodes.reverse 2 [] 0 [] 0 nU bvs mls 2).addFuns 0 funs with
  | some st => st.addLits mls
  | none => none

/-- Number of uninterpreted sorts needed by the sorts of `a`. -/
@[expose] public def srtsNeed : Lean.RArray Srt → Nat
  | .leaf s => s.need
  | .branch _ l r => max (srtsNeed l) (srtsNeed r)

/-- Number of uninterpreted sorts that `g` declares: enough for all node sorts and signatures. -/
@[expose] public def Goal.nU (g : Goal) : Nat :=
  g.funs.foldl (fun n sig => max n sig.need) (srtsNeed g.srts)

/-- `SortRec` entries for `BitVec` widths `bvs`, starting at sort id `base`. -/
@[expose] public def mkBvSorts (base : Nat) : List Nat → List SortRec
  | [] => []
  | w :: ws => ⟨UInt32.ofNat base, .bv, UInt32.ofNat w, 0⟩ :: mkBvSorts (base + 1) ws

/-- Kind of the sort record of slot `j`: a datatype if `j` is in `ds`, else uninterpreted. -/
@[expose] public def slotKind (ds : List Nat) (j : Nat) : SortKind :=
  if ds.contains j then .dt else .usort

/-- Sort table declaring `nU` slots (datatypes for the slots in `ds`, uninterpreted sorts
otherwise) followed by `BitVec` widths `bvs`. -/
@[expose] public def mkSorts (nU : Nat) (bvs : List Nat := []) (ds : List Nat := []) :
    Array SortRec :=
  #[⟨0, .bool, 0, 0⟩, ⟨1, .int, 0, 0⟩, ⟨2, .real, 0, 0⟩] ++
    ((List.range nU).map fun j =>
      (⟨UInt32.ofNat (j + 3), slotKind ds j, UInt32.ofNat j, 0⟩ : SortRec)).toArray ++
    (mkBvSorts (nU + 3) bvs).toArray

/-- The final checks of `encode`, with `n` the number of nodes of `g`. -/
@[expose] public def Goal.finalOk (g : Goal) (n : Nat) : Bool :=
  decide (g.srts.get 0 = .bool) && decide (g.srts.get 1 = .bool) &&
    g.roots.all (g.child n .bool) &&
    g.bvWidths.all (fun w => decide (0 < w) && decide (w < maxBvWidth)) &&
    srtsBvOk g.bvWidths g.srts && g.funs.all (FnSig.bvOk g.bvWidths) &&
    decide (g.nU + 3 + g.bvWidths.length < sizeBound)

/-- Whether `s` uses slots as declared: `dt j` exactly for the datatype slots `ds`. -/
@[expose] public def Srt.dtOk (ds : List Nat) : Srt → Bool
  | .usort j => !ds.contains j
  | .dt j => ds.contains j
  | _ => true

/-- Whether all sorts of `sig` use slots as declared. -/
@[expose] public def FnSig.dtOk (ds : List Nat) (sig : FnSig) : Bool :=
  sig.ret.dtOk ds && sig.args.all (Srt.dtOk ds)

/-- Whether all sorts of `a` use slots as declared. -/
@[expose] public def srtsDtOk (ds : List Nat) : Lean.RArray Srt → Bool
  | .leaf s => s.dtOk ds
  | .branch _ l r => srtsDtOk ds l && srtsDtOk ds r

/-- The selectors `sels` of a constructor with argument sorts `args` of datatype `.dt j`:
selector `i` has signature `[.dt j] → args[i]`. -/
@[expose] public def selsOk (funs : List FnSig) (j : Nat) : List Srt → List Nat → Bool
  | [], [] => true
  | a :: as, s :: ss => decide (funs[s]? = some ⟨[.dt j], a⟩) && selsOk funs j as ss
  | _, _ => false

/-- Constructor `ct` of datatype `.dt j` has signature `ct.args → .dt j` and matching
selectors. -/
@[expose] public def CtorSpec.ok (funs : List FnSig) (j : Nat) (ct : CtorSpec) : Bool :=
  decide (funs[ct.fn]? = some ⟨ct.args, .dt j⟩) && selsOk funs j ct.args ct.sels

/-- The datatype slots of `g`. -/
@[expose] public def Goal.ds (g : Goal) : List Nat := g.dts.map (·.slot)

/-- The constructor and selector function indices of `g.dts` (constructors first). -/
@[expose] public def Goal.dtSyms (g : Goal) : List Nat :=
  g.dts.flatMap (fun d => d.ctors.map (·.fn)) ++ g.dts.flatMap (fun d => d.ctors.flatMap (·.sels))

/-- The datatype declarations of `g` are consistent with its sorts and signatures, declare
distinct slots with non-empty constructor lists, and use distinct constructor and selector
functions. -/
@[expose] public def Goal.dtsOk (g : Goal) : Bool :=
  srtsDtOk g.ds g.srts && g.funs.all (FnSig.dtOk g.ds) &&
    g.dts.all (fun d => decide (d.slot < g.nU) && d.ctors.all (CtorSpec.ok g.funs d.slot)) &&
    g.dts.all (fun d => !d.ctors.isEmpty) && natListNodupB g.ds && natListNodupB g.dtSyms

/-- Kind of the symbol standing for `src`: constructors and selectors of `dts` get their own
kinds. -/
@[expose] public def symKind (dts : List DtSpec) : SymSrc → SymKind
  | .fn f =>
    if dts.any (fun d => d.ctors.any (·.fn == f)) then .ctorSym
    else if dts.any (fun d => d.ctors.any (·.sels.contains f)) then .selSym
    else .funSym
  | .atom _ | .qf .. | .sk .. => .funSym
  | .bvar => .varSym

/-- The symbol record of `e` with its kind. -/
@[expose] public def SymEntry.wireRec (dts : List DtSpec) (e : SymEntry) : SymRec :=
  { e.symRec with kind := symKind dts e.src }

/-- `PROB.DT` entry of a datatype declaration (sort id `slot + 3`). -/
@[expose] public def DtSpec.toWire (d : DtSpec) : DtDeclWire :=
  ⟨UInt32.ofNat (d.slot + 3), (d.ctors.map fun ct =>
    (⟨UInt32.ofNat ct.fn, (ct.sels.map UInt32.ofNat).toArray⟩ : DtCtorWire)).toArray⟩

/-! ## Quantifier bodies

In the main pass a quantifier node `k` is encoded like a Boolean atom `q` (a fresh nullary
symbol). After all nodes, `encQuants` adds, for every quantifier `∀/∃ ȳ, φ(x̄, ȳ)` with head
`H(x̄)` (the atom `q`, or for a quantifier nested in a body a fresh symbol `Q(x̄)`), the
assertions
* `∀`: `∀x̄ȳ. H ⇒ φ` and `∀x̄. φ(x̄, sk(x̄)) ⇒ H`,
* `∃`: `∀x̄ȳ. H ∨ ¬φ` and `∀x̄. H ⇒ φ(x̄, sk(x̄))`,
with fresh Skolem symbols `sk`. Bound variables are fresh `varSym` symbols; `forall` nodes are
`pooled` nodes `[x₁, …, xₙ, body]`. -/

/-- Append symbol `m` applied to `ids` (a `symRef` node if `ids = []`). -/
@[expose] public def EncState.pushSymApp (st : EncState) (m : Nat) (ids : List Nat) (s : Srt) :
    Option EncState :=
  match ids with
  | [] => st.push (mkNodeRec .symRef .symRef m 0 s st.nU st.bvs)
  | _ :: _ => st.pushApp m ids s

/-- Append `∀ xs, b` (`b` itself if `xs = []`); returns the state and the node. The children
must be earlier nodes. -/
@[expose] public def EncState.forallOver (st : EncState) (xs : List Nat) (b : Nat) :
    Option (EncState × Nat) :=
  match xs with
  | [] => some (st, b)
  | _ :: _ =>
    if (xs ++ [b]).all (fun i => decide (i < st.nNodes)) then
      (st.pushPooled .forallOp (xs ++ [b]) .bool).map fun st' => (st', st.nNodes)
    else none

/-- Declare bound variables of sorts `ss`: a `varSym` symbol and its `symRef` node each; returns
the state and the `(node, sort)` pairs. -/
@[expose] public def EncState.addVars (st : EncState) :
    List Srt → Option (EncState × List (Nat × Srt))
  | [] => some (st, [])
  | s :: ss =>
    match st.addSym .bvar ⟨[], s⟩ with
    | some st₁ =>
      match st₁.push (mkNodeRec .symRef .symRef st.nSyms 0 s st.nU st.bvs) with
      | some st₂ =>
        match st₂.addVars ss with
        | some (st₃, vs) => some (st₃, (st₁.nNodes, s) :: vs)
        | none => none
      | none => none
    | none => none

/-- Declare the Skolem symbols `sk_i : ts → s_i` for the remaining binder sorts `rs` (starting
at binder `i`) of the quantifier `(all, ss, b)` and append `sk_i(xs)`; returns the `(node, sort)`
pairs. -/
@[expose] public def EncState.addSkolems (funs : List FnSig) (all : Bool) (ss : List Srt)
    (b : QTerm) (ts : List Srt) (xs : List Nat) (st : EncState) (i : Nat) :
    List Srt → Option (EncState × List (Nat × Srt))
  | [] => some (st, [])
  | s :: rs =>
    match st.addSym (.sk funs all ss b i) ⟨ts, s⟩ with
    | some st₁ =>
      match st₁.pushSymApp st.nSyms xs s with
      | some st₂ =>
        match st₂.addSkolems funs all ss b ts xs (i + 1) rs with
        | some (st₃, vs) => some (st₃, (st₁.nNodes, s) :: vs)
        | none => none
      | none => none
    | none => none

/-- State of the quantifier pass: the encoder state and the extra assertions (newest first). -/
public abbrev QSt := EncState × List Nat

/-- Encode the binary operation `op` on the terms encoded by `ea`, `eb` (both of sort `sa`) with
result sort `s`. -/
@[expose] public def encQBin (σ : QSt) (op : NodeOp) (sa s : Srt)
    (ea eb : QSt → Option (QSt × Nat × Srt)) : Option (QSt × Nat × Srt) :=
  match ea σ with
  | some (σ₁, a', sa') =>
    if sa' = sa then
      match eb σ₁ with
      | some (σ₂, b', sb') =>
        if sb' = sa then (σ₂.1.push2 op a' b' s).map fun st₃ => ((st₃, σ₂.2), σ₂.1.nNodes, s)
        else none
      | none => none
    else none
  | none => none

/-- Add `∀ x̄ ȳ. H ⇒ φ` (`∀`) or `∀ x̄ ȳ. H ∨ ¬φ` (`∃`) for the quantifier `(all, ss)` with head
node `h` over the bound variables `xs`; `eb pos neg env` encodes its body at polarity
`(pos, neg)` with bound variables `env`. -/
@[expose] public def encQA1 (all : Bool) (ss : List Srt) (xs : List (Nat × Srt)) (h : Nat)
    (eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)) (σ : QSt) :
    Option QSt :=
  match σ.1.addVars ss with
  | some (st₁, ys) =>
    match eb all (!all) (xs ++ ys) (st₁, σ.2) with
    | some ((st₂, as₂), φ, .bool) =>
      match (if all then (st₂.push2 .implies h φ .bool).map fun st => (st, st₂.nNodes)
        else (st₂.push1 .not φ .bool).bind fun st =>
          (st.push2 .or h st₂.nNodes .bool).map fun st' => (st', st.nNodes)) with
      | some (st₃, c₁) =>
        (st₃.forallOver ((xs ++ ys).map (·.1)) c₁).map fun (st₄, a₁) => (st₄, a₁ :: as₂)
      | none => none
    | _ => none
  | none => none

/-- Add `∀ x̄. φ(x̄, sk(x̄)) ⇒ H` (`∀`) or `∀ x̄. H ⇒ φ(x̄, sk(x̄))` (`∃`) for the quantifier
`(all, ss, b)` with head node `h` over the bound variables `xs`, with fresh Skolem symbols. -/
@[expose] public def encQA2 (funs : List FnSig) (all : Bool) (ss : List Srt) (b : QTerm)
    (xs : List (Nat × Srt)) (h : Nat)
    (eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)) (σ : QSt) :
    Option QSt :=
  match σ.1.addSkolems funs all ss b (xs.map (·.2)) (xs.map (·.1)) 0 ss with
  | some (st₁, sks) =>
    match eb (!all) all (xs ++ sks) (st₁, σ.2) with
    | some ((st₂, as₂), φ, .bool) =>
      match (if all then st₂.push2 .implies φ h .bool else st₂.push2 .implies h φ .bool) with
      | some st₃ =>
        (st₃.forallOver (xs.map (·.1)) st₂.nNodes).map fun (st₄, a₂) => (st₄, a₂ :: as₂)
      | none => none
    | _ => none
  | none => none

/-- Add the assertions of the quantifier `(all, ss, b)` with head node `h` at polarity
`(pos, neg)` over the bound variables `xs`: `encQA1` if the head may be true (`∀`) or false
(`∃`) in a refutation, and `encQA2` in the other case. -/
@[expose] public def encQJob (funs : List FnSig) (all pos neg : Bool) (ss : List Srt) (b : QTerm)
    (xs : List (Nat × Srt)) (h : Nat)
    (eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)) (σ : QSt) :
    Option QSt :=
  if ss.isEmpty || !ss.all (fun s => decide (s.need ≤ σ.1.nU) && s.bvOk σ.1.bvs) then none else
  match (if (if all then pos else neg) then encQA1 all ss xs h eb σ else some σ) with
  | some σ₁ => if (if all then neg else pos) then encQA2 funs all ss b xs h eb σ₁ else some σ₁
  | none => none

/-- Encode the quantifier `(all, ss, b)` at polarity `(pos, neg)` nested in a body with bound
variables `env`: a fresh symbol `Q` over the sorts of `env`, the node `Q(env)`, and the
assertions of the quantifier with head `Q(zs)` over fresh variables `zs`. -/
@[expose] public def encQNest (funs : List FnSig) (pos neg : Bool) (env : List (Nat × Srt))
    (all : Bool) (ss : List Srt) (b : QTerm)
    (eb : Bool → Bool → List (Nat × Srt) → QSt → Option (QSt × Nat × Srt)) (σ : QSt) :
    Option (QSt × Nat × Srt) :=
  match σ.1.addSym (.qf funs all ss b) ⟨env.map (·.2), .bool⟩ with
  | some st₁ =>
    match st₁.pushSymApp σ.1.nSyms (env.map (·.1)) .bool with
    | some st₂ =>
      match st₂.addVars (env.map (·.2)) with
      | some (st₃, zs) =>
        match st₃.pushSymApp σ.1.nSyms (zs.map (·.1)) .bool with
        | some st₄ =>
          (encQJob funs all pos neg ss b zs st₃.nNodes eb (st₄, σ.2)).map
            fun σ' => (σ', st₁.nNodes, .bool)
        | none => none
      | none => none
    | none => none
  | none => none

mutual

/-- Encode the quantifier-body term `t` with bound variables `env` (`(node, sort)` by level) at
polarity `(pos, neg)` in a goal with `n` nodes; returns the state, the node of `t` and its sort. -/
@[expose] public def encQ (g : Goal) (L n : Nat) (pos neg : Bool) (env : List (Nat × Srt))
    (σ : QSt) : QTerm → Option (QSt × Nat × Srt)
  | .gnd k => if k < n then some (σ, Goal.nid L k, g.srts.get k) else none
  | .bvar i =>
    match env[i]? with
    | some (x, s) => some (σ, x, s)
    | none => none
  | .app f args =>
    match g.funs[f]? with
    | some sig =>
      match encQArgs g L n (pos || neg) (pos || neg) env σ sig.args args with
      | some (σ₁, ids) =>
        (σ₁.1.pushSymApp f ids sig.ret).map fun st₂ => ((st₂, σ₁.2), σ₁.1.nNodes, sig.ret)
      | none => none
    | none => none
  | .not a =>
    match encQ g L n neg pos env σ a with
    | some (σ₁, a', .bool) =>
      (σ₁.1.push1 .not a' .bool).map fun st₂ => ((st₂, σ₁.2), σ₁.1.nNodes, .bool)
    | _ => none
  | .neg a =>
    match encQ g L n pos neg env σ a with
    | some (σ₁, a', .int) =>
      (σ₁.1.push1 .intNegOp a' .int).map fun st₂ => ((st₂, σ₁.2), σ₁.1.nNodes, .int)
    | _ => none
  | .mulLit z a =>
    match encQ g L n pos neg env σ a with
    | some (σ₁, a', .int) =>
      match σ₁.1.pushLit z with
      | some st₂ =>
        (st₂.push2 .intMul σ₁.1.nNodes a' .int).map fun st₃ => ((st₃, σ₁.2), st₂.nNodes, .int)
      | none => none
    | _ => none
  | .and a b => encQBin σ .and .bool .bool (encQ g L n pos neg env · a) (encQ g L n pos neg env · b)
  | .or a b => encQBin σ .or .bool .bool (encQ g L n pos neg env · a) (encQ g L n pos neg env · b)
  | .imp a b =>
    encQBin σ .implies .bool .bool (encQ g L n neg pos env · a) (encQ g L n pos neg env · b)
  | .iff a b =>
    encQBin σ .eq .bool .bool (encQ g L n (pos || neg) (pos || neg) env · a)
      (encQ g L n (pos || neg) (pos || neg) env · b)
  | .eq s a b =>
    encQBin σ .eq s .bool (encQ g L n (pos || neg) (pos || neg) env · a)
      (encQ g L n (pos || neg) (pos || neg) env · b)
  | .add a b =>
    encQBin σ .intAdd .int .int (encQ g L n pos neg env · a) (encQ g L n pos neg env · b)
  | .sub a b =>
    encQBin σ .intSub .int .int (encQ g L n pos neg env · a) (encQ g L n pos neg env · b)
  | .le a b =>
    encQBin σ .intLe .int .bool (encQ g L n pos neg env · a) (encQ g L n pos neg env · b)
  | .lt a b =>
    encQBin σ .intLt .int .bool (encQ g L n pos neg env · a) (encQ g L n pos neg env · b)
  | .qall ss b => encQNest g.funs pos neg env true ss b (encQ g L n · · · · b) σ
  | .qex ss b => encQNest g.funs pos neg env false ss b (encQ g L n · · · · b) σ
  termination_by structural t => t

/-- Encode the arguments `args` at sorts `ss`; returns their nodes. -/
@[expose] public def encQArgs (g : Goal) (L n : Nat) (pos neg : Bool) (env : List (Nat × Srt))
    (σ : QSt) : List Srt → QArgs → Option (QSt × List Nat)
  | [], .nil => some (σ, [])
  | s :: ss, .cons a as =>
    match encQ g L n pos neg env σ a with
    | some (σ₁, a', sa) =>
      if sa = s then
        match encQArgs g L n pos neg env σ₁ ss as with
        | some (σ₂, ids) => some (σ₂, a' :: ids)
        | none => none
      else none
    | none => none
  | _, _ => none
  termination_by structural _ as => as

end

/-- A quantifier node `k` of a goal: `∀` (`all`) or `∃` over `ss` with body `b` at polarity hint
`(pos, neg)`. -/
public structure QItem where
  k : Nat
  all : Bool
  pos : Bool
  neg : Bool
  ss : List Srt
  b : QTerm

/-- Quantifier nodes of `ns`, the first of which is node `k`. -/
@[expose] public def quantNodes (k : Nat) : List Node → List QItem
  | [] => []
  | .qall pos neg ss b :: ns =>
    ⟨k, true, pos, neg, ss, b⟩ :: withNat (k + 1) fun k' => quantNodes k' ns
  | .qex pos neg ss b :: ns =>
    ⟨k, false, pos, neg, ss, b⟩ :: withNat (k + 1) fun k' => quantNodes k' ns
  | _ :: ns => withNat (k + 1) fun k' => quantNodes k' ns

/-- Add the assertions of the quantifier nodes `qs` of a goal with `n` nodes. Every `forall`
node is a top-level assertion of the PROB (`TacticProbWf.forallOk` relies on this); a `forall`
node must not occur under other structure. -/
@[expose] public def encQuants (g : Goal) (L n : Nat) (σ : QSt) : List QItem → Option QSt
  | [] => some σ
  | q :: qs =>
    if q.k < n ∧ g.srts.get q.k = .bool then
      match encQJob g.funs q.all q.pos q.neg q.ss q.b [] (Goal.nid L q.k)
          (encQ g L n · · · · q.b) σ with
      | some σ' => encQuants g L n σ' qs
      | none => none
    else none

/-- A binder sort of a quantifier: not a datatype, and no datatype slot as `usort`. -/
@[expose] public def qBinderOk (ds : List Nat) : Srt → Bool
  | .dt _ => false
  | s => s.dtOk ds

mutual
/-- `t` has binder sorts accepted by `qBinderOk` and applies no constructor or selector `syms`. -/
@[expose] public def QTerm.dtFree (ds syms : List Nat) : QTerm → Bool
  | .gnd _ | .bvar _ => true
  | .app f as => !syms.contains f && QArgs.dtFree ds syms as
  | .not a | .neg a | .mulLit _ a => a.dtFree ds syms
  | .and a b | .or a b | .imp a b | .iff a b | .eq _ a b | .add a b | .sub a b | .le a b
  | .lt a b => a.dtFree ds syms && b.dtFree ds syms
  | .qall ss b | .qex ss b => ss.all (qBinderOk ds) && b.dtFree ds syms
  termination_by structural t => t
/-- `QTerm.dtFree` on argument lists. -/
@[expose] public def QArgs.dtFree (ds syms : List Nat) : QArgs → Bool
  | .nil => true
  | .cons a as => a.dtFree ds syms && QArgs.dtFree ds syms as
  termination_by structural as => as
end

/-- A quantifier node has `qBinderOk` binder sorts and a `QTerm.dtFree` body. -/
@[expose] public def Node.quantDtOk (ds syms : List Nat) : Node → Bool
  | .qall _ _ ss b | .qex _ _ ss b => ss.all (qBinderOk ds) && b.dtFree ds syms
  | _ => true

/-- The quantifier nodes of `g` satisfy `Node.quantDtOk` (datatype binders are not supported). -/
@[expose] public def Goal.quantDtOk (g : Goal) : Bool :=
  g.nodes.all (Node.quantDtOk g.ds g.dtSyms)

/-- The `CPC1` problem asserting the roots of `g` (`none` if `g` violates the conventions of
`Goal`, a table would overflow `u32` ids, or a literal exceeds the limb bound). -/
@[expose] public def encode (g : Goal) : Option SundanceProb :=
  match g.nodes with
  | n0 :: n1 :: rest =>
    if !(n0 == .tt && n1 == .ff) then none else
    match EncState.start g.nU g.funs (mulLits rest) g.bvWidths with
    | some st0 =>
      let L := st0.nNodes - 2
      match encNodes g L st0 2 rest with
      | some (st1, n) =>
        match encQuants g L n (st1, []) (quantNodes 2 rest) with
        | some (st, qas) =>
          if g.finalOk n && g.dtsOk && g.quantDtOk then
            some (mkSundanceProb (mkSorts st.nU st.bvs g.ds)
              (st.symsR.reverse.map (·.wireRec g.dts)).toArray
              st.nodes st.pool st.lits
              ((g.roots.map fun r => UInt32.ofNat (Goal.nid L r)) ++
                qas.reverse.map UInt32.ofNat).toArray #[]
              (g.dts.map DtSpec.toWire).toArray)
          else none
        | none => none
      | none => none
    | none => none
  | _ => none

/-! ## Mixed `QF_UFLIA` finite-image `usort → Int` goal lowering -/

/-- Whether `s` is `.int`. -/
@[expose] public def Srt.hasInt : Srt → Bool
  | .int => true
  | _ => false

/-- Whether `sig` mentions `.int`. -/
@[expose] public def FnSig.hasInt (sig : FnSig) : Bool :=
  sig.ret.hasInt || sig.args.any Srt.hasInt

/-- Whether any sort in `a` is `.int`. -/
@[expose] public def srtsHasInt : Lean.RArray Srt → Bool
  | .leaf s => s.hasInt
  | .branch _ l r => srtsHasInt l || srtsHasInt r

/-- Whether `g` mentions `.int` in any node sort or function signature. -/
@[expose] public def Goal.hasInt (g : Goal) : Bool :=
  srtsHasInt g.srts || g.funs.any FnSig.hasInt

/-- Node `k` of `g` matches `g.srts.get k` and only references earlier well-sorted children. -/
@[expose] public def Goal.nodeSorted (g : Goal) (k : Nat) : Node → Bool
  | .atom s => decide (g.srts.get k = s)
  | .app f args =>
    match g.funs[f]? with
    | some sig => decide (g.srts.get k = sig.ret) && g.children k sig.args args
    | none => false
  | .tt | .ff => decide (g.srts.get k = .bool)
  | .not a => decide (g.srts.get k = .bool) && g.child k .bool a
  | .and a b | .or a b | .imp a b | .iff a b =>
    decide (g.srts.get k = .bool) && g.child k .bool a && g.child k .bool b
  | .eq s a b => decide (g.srts.get k = .bool) && g.child k s a && g.child k s b
  | .intLit _ => decide (g.srts.get k = .int)
  | .add a b | .sub a b => decide (g.srts.get k = .int) && g.child k .int a && g.child k .int b
  | .neg a | .mulLit _ a => decide (g.srts.get k = .int) && g.child k .int a
  | .le a b | .lt a b => decide (g.srts.get k = .bool) && g.child k .int a && g.child k .int b
  | .bvLit w _ => decide (g.srts.get k = .bv w)
  | .bvnot w a | .bvneg w a => decide (g.srts.get k = .bv w) && g.child k (.bv w) a
  | .bvand w a b | .bvor w a b | .bvxor w a b | .bvadd w a b | .bvsub w a b | .bvmul w a b
  | .bvudiv w a b | .bvurem w a b | .bvsdiv w a b | .bvsrem w a b | .bvsmod w a b
  | .bvshl w a b | .bvlshr w a b | .bvashr w a b =>
    decide (g.srts.get k = .bv w) && g.child k (.bv w) a && g.child k (.bv w) b
  | .bvconcat w₁ w₂ a b =>
    decide (g.srts.get k = .bv (w₁ + w₂)) && g.child k (.bv w₁) a && g.child k (.bv w₂) b
  | .bvult w a b | .bvule w a b | .bvslt w a b | .bvsle w a b =>
    decide (g.srts.get k = .bool) && g.child k (.bv w) a && g.child k (.bv w) b
  | .ite s p a b =>
    decide (g.srts.get k = s) && g.child k .bool p && g.child k s a && g.child k s b
  | .qall _ _ _ _ | .qex _ _ _ _ => false

/-- Nodes `ns` (starting at index `k`) and all roots of `g` are well-sorted. -/
@[expose] public def Goal.nodesSorted (g : Goal) (k : Nat) : List Node → Bool
  | [] => g.roots.all (g.child k .bool)
  | n :: ns => g.nodeSorted k n && withNat (k + 1) fun k' => g.nodesSorted k' ns

/-- Whether `g` mixes uninterpreted sorts with `Int` (without `BitVec`) and is well-sorted for
`usort → Int` lowering. -/
@[expose] public def Goal.mixUflia (g : Goal) : Bool :=
  g.bvWidths.isEmpty && decide (0 < g.nU) && g.hasInt && g.nodesSorted 0 g.nodes

/-- Lower uninterpreted sorts to `.int`. -/
@[expose] public def Srt.lowerUflia : Srt → Srt
  | .usort _ => .int
  | s => s

/-- Lower uninterpreted sorts in a function signature to `.int`. -/
@[expose] public def FnSig.lowerUflia (sig : FnSig) : FnSig :=
  { args := sig.args.map Srt.lowerUflia, ret := sig.ret.lowerUflia }

/-- Lower uninterpreted sorts in a node operation to `.int`. -/
@[expose] public def Node.lowerUflia : Node → Node
  | .atom s => .atom s.lowerUflia
  | .eq s a b => .eq s.lowerUflia a b
  | .ite s p a b => .ite s.lowerUflia p a b
  | n => n

/-- Map `Srt.lowerUflia` across a sort `RArray`. -/
@[expose] public def srtsLowerUflia : Lean.RArray Srt → Lean.RArray Srt
  | .leaf s => .leaf s.lowerUflia
  | .branch p l r => .branch p (srtsLowerUflia l) (srtsLowerUflia r)

/-- Lower all uninterpreted sorts of a mixed `QF_UFLIA` goal `g` to `.int` (identity when
`g.mixUflia = false`, so pure `UF + Prop`, pure `LIA`, and `BitVec` goals are unchanged, and on
goals with datatypes). -/
@[expose] public def Goal.lowerUfliaRaw (g : Goal) : Goal :=
  if g.mixUflia && g.dts.isEmpty then
    { funs := g.funs.map FnSig.lowerUflia
      nodes := g.nodes.map Node.lowerUflia
      srts := srtsLowerUflia g.srts
      roots := g.roots
      bvWidths := g.bvWidths }
  else g

/-- An `Int` trichotomy clause `(a = b) ∨ (a < b ∨ b < a)` to append to an `Int` goal:
either reusing an existing `Node.eq .int a b` node `eqId`, or creating a fresh one. -/
public inductive TriItem where
  | reuseEq (eqId a b : Nat)
  | freshEq (a b : Nat)

/-- Non-root `Node.eq .int a b` nodes of `ns` (starting at index `k`). -/
@[expose] public def collectReuseEq (roots : List Nat) (k : Nat) : List Node → List TriItem
  | [] => []
  | .eq .int a b :: ns =>
    let rest := withNat (k + 1) fun k' => collectReuseEq roots k' ns
    if roots.contains k then rest else .reuseEq k a b :: rest
  | _ :: ns => withNat (k + 1) fun k' => collectReuseEq roots k' ns

/-- Existing `.int` equality pairs `(a, b)` and non-nullary applications `(f, k, args)`. -/
@[expose] public def collectEqPairsAndApps (k : Nat) :
    List Node → List (Nat × Nat) → List (Nat × Nat × List Nat) →
      List (Nat × Nat) × List (Nat × Nat × List Nat)
  | [], eqsR, appsR => (eqsR, appsR.reverse)
  | nd :: ns, eqsR, appsR =>
    let (eqsR', appsR') := match nd with
      | .eq .int a b => ((a, b) :: eqsR, appsR)
      | .app f (a :: as) => (eqsR, (f, k, a :: as) :: appsR)
      | _ => (eqsR, appsR)
    withNat (k + 1) fun k' => collectEqPairsAndApps k' ns eqsR' appsR'

/-- Whether `(u, v)` (in either order) is already in `eqs`. -/
@[expose] public def hasIntEqPair (eqs : List (Nat × Nat)) (u v : Nat) : Bool :=
  eqs.any fun (a, b) => (a == u && b == v) || (a == v && b == u)

/-- Record `(min u v, max u v)` if `u ≠ v`, both are `.int` nodes `< N`, and no `.int` equality
node for `(u, v)` already exists. -/
@[expose] public def pushFreshPair (g : Goal) (N : Nat) (eqs : List (Nat × Nat)) (u v : Nat)
    (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  if u == v then acc
  else
    let (lo, hi) := if u < v then (u, v) else (v, u)
    if g.child N .int lo && g.child N .int hi &&
        !hasIntEqPair eqs lo hi && !(acc.contains (lo, hi)) then
      (lo, hi) :: acc
    else acc

/-- Record fresh `.int` argument pairs between two applications of the same symbol. -/
@[expose] public def pushArgPairs (g : Goal) (N : Nat) (eqs : List (Nat × Nat)) :
    List Nat → List Nat → List (Nat × Nat) → List (Nat × Nat)
  | a :: as, b :: bs, acc => pushArgPairs g N eqs as bs (pushFreshPair g N eqs a b acc)
  | _, _, acc => acc

/-- Compare `(f₁, id₁, args₁)` against later applications in `apps`. -/
@[expose] public def collectAppPairsAgainst (g : Goal) (N : Nat) (eqs : List (Nat × Nat))
    (f₁ id₁ : Nat) (args₁ : List Nat) :
    List (Nat × Nat × List Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | (f₂, id₂, args₂) :: rest, acc =>
    collectAppPairsAgainst g N eqs f₁ id₁ args₁ rest <|
      if f₁ == f₂ then pushFreshPair g N eqs id₁ id₂ (pushArgPairs g N eqs args₁ args₂ acc)
      else acc

/-- Collect all fresh `.int` congruence pairs across `apps`. -/
@[expose] public def collectAllAppPairs (g : Goal) (N : Nat) (eqs : List (Nat × Nat)) :
    List (Nat × Nat × List Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc.reverse
  | (f, id, args) :: rest, acc =>
    collectAllAppPairs g N eqs rest (collectAppPairsAgainst g N eqs f id args rest acc)

/-- Trichotomy items needed by `g` (with `N = g.nodes.length`). -/
@[expose] public def Goal.triItems (g : Goal) (N : Nat) : List TriItem :=
  let reuse := collectReuseEq g.roots 0 g.nodes
  let (eqs, apps) := collectEqPairsAndApps 0 g.nodes [] []
  let fresh := (collectAllAppPairs g N eqs apps []).filterMap fun (u, v) =>
    if g.child N .int u && g.child N .int v then some (.freshEq u v) else none
  reuse ++ fresh

/-- Appended nodes and root indices for `items`, starting at node index `cur`. -/
@[expose] public def buildTriNodes (cur : Nat) : List TriItem → List Node × List Nat
  | [] => ([], [])
  | .reuseEq eqId a b :: rest =>
    withNat (cur + 1) fun c1 => withNat (c1 + 1) fun c2 =>
    withNat (c2 + 1) fun c3 => withNat (c3 + 1) fun next =>
      let (ns, rs) := buildTriNodes next rest
      (.lt a b :: .lt b a :: .or cur c1 :: .or eqId c2 :: ns, c3 :: rs)
  | .freshEq a b :: rest =>
    withNat (cur + 1) fun c1 => withNat (c1 + 1) fun c2 =>
    withNat (c2 + 1) fun c3 => withNat (c3 + 1) fun c4 =>
    withNat (c4 + 1) fun next =>
      let (ns, rs) := buildTriNodes next rest
      (.eq .int a b :: .lt a b :: .lt b a :: .or c1 c2 :: .or cur c3 :: ns, c4 :: rs)

/-- Pre-assert `Int` trichotomy `(u = v) ∨ (u < v ∨ v < u)` on `.usort`-free, `BitVec`-free `Int`
goals so `LiraSmt2` never appends new assertions to `PROB` when refuting disequalities or UF
congruence. -/
@[expose] public def Goal.addIntTri (g : Goal) : Goal :=
  if g.bvWidths.isEmpty && decide (g.nU = 0) && g.hasInt && g.nodesSorted 0 g.nodes then
    let N := g.nodes.length
    match g.triItems N with
    | [] => g
    | items =>
      let (extraNs, extraRs) := buildTriNodes N items
      { g with
        nodes := g.nodes ++ extraNs
        srts := .branch N g.srts (.leaf .bool)
        roots := g.roots ++ extraRs }
  else g

/-- Lower uninterpreted sorts of a mixed `QF_UFLIA` goal to `.int` and pre-assert any needed
`Int` trichotomy clauses. -/
@[expose] public def Goal.lowerUflia (g : Goal) : Goal :=
  g.lowerUfliaRaw.addIntTri

/-- Whether `Goal.lowerUflia` modifies `g`. -/
public def Goal.needsLowerUflia (g : Goal) : Bool :=
  g.mixUflia ||
    (g.bvWidths.isEmpty && decide (g.nU = 0) && g.hasInt && g.nodesSorted 0 g.nodes &&
      !(g.triItems g.nodes.length).isEmpty)

end LeanQbe.T.Examples.Sundance.Tactic
