module

public import LeanQbe.T.Module
public import LeanQbe.T.OptUtil

/-!
# Acyclic Small-Callee Inlining (`Module.inline`, `Module.inlinePolicy`)

Pure 100%-PHOAS module-level small-callee inliner (`Module.inline`) with zero de Bruijn shifting:

* `exprSize` / `Func.size` / `Fn.size`: unit-erased IR node-count size metric.
* `spliceRet`: splices a callee body instantiated at `Arg V` and caller label type `L`, flattening
  two-level operands `Arg (Arg V)` directly to `Arg V` (handling both `.var` and `.imm` call
  arguments with no extra `copy` bindings) and rewriting every `.ret vs` to `.jump joinLbl vs`.
  Internal `.group` labels remain directly bound in `L`.
* `inlineExpr` / `Func.inline` / `Fn.inline`: replaces matching `.call f args k` sites with a
  1-block `.group (sig := [bs])` hosting `fun xs => inlineExpr cands (k xs)` and entering
  `spliceRet joinLbl (callee (Arg V) L args)`.
* `Module.inline`: walks `M.fns` in acyclic callees-first order, accumulating already-inlined
  small safe callees (`size ≤ maxSize` and `checkCallsOk`) while keeping `M.fns` order,
  signatures, `externs`, `exits`, `sigs`, and `namesNodup` unchanged.

Correctness (`LeanQbe/T/InlineLemmas.lean`): `spliceRet_wp`, `inline_wp`, `inline_wf`,
`inline_callsOk`, `Module.inline_ok`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T

/-! ## IR size measurement -/

mutual
/-- Count IR nodes of a unit-erased expression (`0`-cost PHOAS traversal). -/
def exprSize {rs : List Ty} (e : Expr (fun _ => Unit) (fun _ => Unit) rs) : Nat :=
  Expr.casesOn (motive_1 := fun _ => Nat) e
    (fun {ts} _ k => 1 + exprSize (k (Tup.units ts)))
    (fun _ k => 1 + exprSize (k ()))
    (fun _ k => 1 + exprSize (k ()))
    (fun _ _ k => 1 + exprSize (k ()))
    (fun _ _ k => 1 + exprSize k)
    (fun _ _ bs _ k _ => 1 + exprSize (k (Tup.units bs)))
    (fun _ _ bs _ _ k => 1 + exprSize (k (Tup.units bs)))
    (fun _ _ bs _ k => 1 + exprSize (k (Tup.units bs)))
    (fun _ _ {ts} body k => 1 + exprSize (body () ()) + exprSize (k (Tup.units ts)))
    (fun _ t e => 1 + exprSize t + exprSize e)
    (fun _ _ => 1) (fun _ => 1) (fun _ _ _ => 1) 1
    (fun {sig} bodies k =>
      1 + blocksSize (bodies (Tup.units sig)) + exprSize (k (Tup.units sig)))
termination_by structural e

/-- Count IR nodes across a block list. -/
def blocksSize {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) : Nat :=
  Blocks.casesOn (motive_2 := fun _ _ => Nat) bs 0 fun {ts} {_} b rest =>
    exprSize (b (Tup.units ts)) + blocksSize rest
termination_by structural bs
end

/-- Body node count of a closed function `Func`. -/
def Func.size {as rs : List Ty} (f : Func as rs) : Nat :=
  exprSize (f (fun _ => Unit) (fun _ => Unit) (Tup.units as))

/-- Body node count of a named function `Fn`. -/
def Fn.size (fn : Fn) : Nat :=
  Func.size fn.body

/-! ## `.ret`-to-`.jump` splicing (using `OptUtil` operand flattening) -/

mutual
/-- True iff `e` contains any `.ret` node. -/
def exprHasRet {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ _ k => exprHasRet (k (Tup.units _))
  | .roAddr _ k => exprHasRet (k ())
  | .fnAddr _ k => exprHasRet (k ())
  | .load _ _ k => exprHasRet (k ())
  | .store _ _ k => exprHasRet k
  | .call _ (bs := bs) _ k _ => exprHasRet (k (Tup.units bs))
  | .callTable _ (bs := bs) _ _ k => exprHasRet (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => exprHasRet (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      exprHasRet (body () ()) || exprHasRet (k (Tup.units ts))
  | .jnz _ t e => exprHasRet t || exprHasRet e
  | .jump _ _ | .exit _ _ | .hlt => false
  | .ret _ => true
  | .group (sig := sig) bodies k =>
      blocksHasRet (bodies (Tup.units sig)) || exprHasRet (k (Tup.units sig))

/-- Block-list companion of `exprHasRet`. -/
def blocksHasRet {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => exprHasRet (b (Tup.units _)) || blocksHasRet bs
end

mutual
/-- True iff no `.stackalloc` body in `e` contains a `.ret` node (required for sound
`.ret`-to-`.jump` splicing into a caller join point). -/
def exprStackBodiesNoRet {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → Bool
  | .let_ _ k => exprStackBodiesNoRet (k (Tup.units _))
  | .roAddr _ k => exprStackBodiesNoRet (k ())
  | .fnAddr _ k => exprStackBodiesNoRet (k ())
  | .load _ _ k => exprStackBodiesNoRet (k ())
  | .store _ _ k => exprStackBodiesNoRet k
  | .call _ (bs := bs) _ k _ => exprStackBodiesNoRet (k (Tup.units bs))
  | .callTable _ (bs := bs) _ _ k => exprStackBodiesNoRet (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => exprStackBodiesNoRet (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      !exprHasRet (body () ()) && exprStackBodiesNoRet (k (Tup.units ts))
  | .jnz _ t e => exprStackBodiesNoRet t && exprStackBodiesNoRet e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group (sig := sig) bodies k =>
      blocksStackBodiesNoRet (bodies (Tup.units sig)) &&
        exprStackBodiesNoRet (k (Tup.units sig))

/-- Block-list companion of `exprStackBodiesNoRet`. -/
def blocksStackBodiesNoRet {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => exprStackBodiesNoRet (b (Tup.units _)) && blocksStackBodiesNoRet bs
end

/-- True iff `fn` has no `.ret` inside any `.stackalloc` body (safe to inline via `spliceRet`). -/
def Fn.stackBodiesNoRet (fn : Fn) : Bool :=
  exprStackBodiesNoRet (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))

mutual
/-- Splice a `.ret`-free callee subexpression (such as a `.stackalloc` body) into a caller
returning `callerRs`, flattening two-level operands and replacing unreachable `.ret` with `.hlt`. -/
def spliceNoRet {V : Ty → Type} {L : List Ty → Type} {calleeRs callerRs : List Ty}
    (e : Expr (Arg V) L calleeRs) : Expr V L callerRs :=
  Expr.casesOn (motive_1 := fun _ => Expr V L callerRs) e
    (fun op k => .let_ (flattenOp op) fun xs => spliceNoRet (k (toArgTup xs)))
    (fun sym k => .roAddr sym fun p => spliceNoRet (k (.var p)))
    (fun sym k => .fnAddr sym fun p => spliceNoRet (k (.var p)))
    (fun t a k => .load t (flattenArg a) fun v => spliceNoRet (k (.var v)))
    (fun v a k => .store (flattenArg v) (flattenArg a) (spliceNoRet k))
    (fun f _ _ args k h =>
      .call f (hint := h) (flattenArgs args) fun xs => spliceNoRet (k (toArgTup xs)))
    (fun tbl _ _ idx args k =>
      .callTable tbl (flattenArg idx) (flattenArgs args) fun xs =>
        spliceNoRet (k (toArgTup xs)))
    (fun fn _ _ args k =>
      .callInd (flattenArg fn) (flattenArgs args) fun xs =>
        spliceNoRet (k (toArgTup xs)))
    (fun size align _ body k =>
      .stackalloc size align
        (fun p d => spliceNoRet (body (.var p) d))
        (fun xs => spliceNoRet (k (toArgTup xs))))
    (fun c t e => .jnz (flattenArg c) (spliceNoRet t) (spliceNoRet e))
    (fun j args => .jump j (flattenArgs args))
    (fun _ => .hlt)
    (fun f _ args => .exit f (flattenArgs args))
    .hlt
    (fun bodies k =>
      .group (fun Js => spliceNoRetB (bodies Js)) (fun Js => spliceNoRet (k Js)))
termination_by structural e

/-- Block-list companion of `spliceNoRet`. -/
def spliceNoRetB {V : Ty → Type} {L : List Ty → Type} {calleeRs callerRs : List Ty}
    {sig : List (List Ty)} (bs : Blocks (Arg V) L calleeRs sig) : Blocks V L callerRs sig :=
  Blocks.casesOn (motive_2 := fun s _ => Blocks V L callerRs s) bs .nil fun b rest =>
    .cons (fun xs => spliceNoRet (b (toArgTup xs))) (spliceNoRetB rest)
termination_by structural bs
end

mutual
/-- Splice a callee body instantiated at `Arg V` and caller label type `L` into a caller
returning `callerRs`, turning every `.ret vs` into `.jump joinLbl (flattenArgs vs)`. -/
def spliceRet {V : Ty → Type} {L : List Ty → Type} {calleeRs callerRs : List Ty}
    (joinLbl : L calleeRs) (e : Expr (Arg V) L calleeRs) : Expr V L callerRs :=
  Expr.casesOn (motive_1 := fun _ => Expr V L callerRs) e
    (fun op k => .let_ (flattenOp op) fun xs => spliceRet joinLbl (k (toArgTup xs)))
    (fun sym k => .roAddr sym fun p => spliceRet joinLbl (k (.var p)))
    (fun sym k => .fnAddr sym fun p => spliceRet joinLbl (k (.var p)))
    (fun t a k => .load t (flattenArg a) fun v => spliceRet joinLbl (k (.var v)))
    (fun v a k => .store (flattenArg v) (flattenArg a) (spliceRet joinLbl k))
    (fun f _ _ args k h =>
      .call f (hint := h) (flattenArgs args) fun xs => spliceRet joinLbl (k (toArgTup xs)))
    (fun tbl _ _ idx args k =>
      .callTable tbl (flattenArg idx) (flattenArgs args) fun xs =>
        spliceRet joinLbl (k (toArgTup xs)))
    (fun fn _ _ args k =>
      .callInd (flattenArg fn) (flattenArgs args) fun xs =>
        spliceRet joinLbl (k (toArgTup xs)))
    (fun size align _ body k =>
      .stackalloc size align
        (fun p d => spliceNoRet (body (.var p) d))
        (fun xs => spliceRet joinLbl (k (toArgTup xs))))
    (fun c t e => .jnz (flattenArg c) (spliceRet joinLbl t) (spliceRet joinLbl e))
    (fun j args => .jump j (flattenArgs args))
    (fun vs => .jump joinLbl (flattenArgs vs))
    (fun f _ args => .exit f (flattenArgs args))
    .hlt
    (fun bodies k =>
      .group (fun Js => spliceRetB joinLbl (bodies Js)) (fun Js => spliceRet joinLbl (k Js)))
termination_by structural e

/-- Block-list companion of `spliceRet`. -/
def spliceRetB {V : Ty → Type} {L : List Ty → Type} {calleeRs callerRs : List Ty}
    (joinLbl : L calleeRs) {sig : List (List Ty)}
    (bs : Blocks (Arg V) L calleeRs sig) : Blocks V L callerRs sig :=
  Blocks.casesOn (motive_2 := fun s _ => Blocks V L callerRs s) bs .nil fun b rest =>
    .cons (fun xs => spliceRet joinLbl (b (toArgTup xs))) (spliceRetB joinLbl rest)
termination_by structural bs
end

/-! ## Callee lookup and PHOAS callsite inlining -/

/-- Look up an inlineable callee matching `(f, as, bs)` in `cands`, returning its typed body. -/
def lookupCallee (cands : List Fn) (f : Sym) (as bs : List Ty) : Option (Func as bs) :=
  List.casesOn cands none fun fn rest =>
    if fn.name == f && fn.stackBodiesNoRet then
      match listTyDecEq fn.as as with
      | isFalse _ => lookupCallee rest f as bs
      | isTrue ha =>
        match listTyDecEq fn.rs bs with
        | isFalse _ => lookupCallee rest f as bs
        | isTrue hr => some (ha ▸ hr ▸ fn.body)
    else lookupCallee rest f as bs
termination_by structural cands

mutual
/-- Inline calls to `cands` in `Expr V L rs`, splicing callee bodies via a 1-block join
`.group` around the call continuation. -/
def inlineExpr (cands : List Fn) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (e : Expr V L rs) : Expr V L rs :=
  Expr.casesOn (motive_1 := fun _ => Expr V L rs) e
    (fun op k => .let_ op fun xs => inlineExpr cands (k xs))
    (fun sym k => .roAddr sym fun p => inlineExpr cands (k p))
    (fun sym k => .fnAddr sym fun p => inlineExpr cands (k p))
    (fun t a k => .load t a fun v => inlineExpr cands (k v))
    (fun v a k => .store v a (inlineExpr cands k))
    (fun f as bs args k h =>
      if h == .noinline then
        .call f (hint := h) args fun xs => inlineExpr cands (k xs)
      else
        Option.casesOn (lookupCallee cands f as bs)
          (.call f (hint := h) args fun xs => inlineExpr cands (k xs))
          fun callee =>
            .group (sig := [bs])
              (fun _ => .cons (fun xs => inlineExpr cands (k xs)) .nil)
              (fun Js => spliceRet Js.1 (callee (Arg V) L args)))
    (fun tbl _ _ idx args k => .callTable tbl idx args fun xs => inlineExpr cands (k xs))
    (fun fn _ _ args k => .callInd fn args fun xs => inlineExpr cands (k xs))
    (fun size align _ body k =>
      .stackalloc size align
        (fun p d => inlineExpr cands (body p d))
        (fun xs => inlineExpr cands (k xs)))
    (fun c t e => .jnz c (inlineExpr cands t) (inlineExpr cands e))
    (fun j args => .jump j args) (fun vs => .ret vs) (fun f _ args => .exit f args) .hlt
    (fun bodies k =>
      .group (fun Js => inlineBlocks cands (bodies Js)) (fun Js => inlineExpr cands (k Js)))
termination_by structural e

/-- Block-list companion of `inlineExpr`. -/
def inlineBlocks (cands : List Fn) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {sig : List (List Ty)} (bs : Blocks V L rs sig) : Blocks V L rs sig :=
  Blocks.casesOn (motive_2 := fun s _ => Blocks V L rs s) bs .nil fun b rest =>
    .cons (fun xs => inlineExpr cands (b xs)) (inlineBlocks cands rest)
termination_by structural bs
end

/-- Inline calls to `cands` inside a closed function `Func`. -/
def Func.inline (cands : List Fn) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  fun V L xs => inlineExpr cands (f V L xs)

/-- Inline calls to `cands` inside a named function `Fn`, keeping `name`, `as`, and `rs`. -/
def Fn.inline (cands : List Fn) (fn : Fn) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.inline cands fn.body⟩

/-! ## Module-level acyclic small-callee and policy-driven inliner -/

/-- Increment the static call-site count for `sym` in an association list. -/
def incCallSite (xs : List (Sym × Nat)) (s : Sym) : List (Sym × Nat) :=
  List.casesOn xs [(s, 1)] fun kn rest =>
    if kn.1 == s then (kn.1, kn.2 + 1) :: rest else kn :: incCallSite rest s
termination_by structural xs

/-- Look up the static call-site count for `sym` (`0` if absent). -/
def lookupCallSite (xs : List (Sym × Nat)) (s : Sym) : Nat :=
  List.casesOn xs 0 fun kn rest => if kn.1 == s then kn.2 else lookupCallSite rest s
termination_by structural xs

mutual
/-- Count static `.call` occurrences per callee symbol inside `Expr`. -/
def exprCallSites {rs : List Ty} (acc : List (Sym × Nat))
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) : List (Sym × Nat) :=
  Expr.casesOn (motive_1 := fun _ => List (Sym × Nat)) e
    (fun {ts} _ k => exprCallSites acc (k (Tup.units ts)))
    (fun _ k => exprCallSites acc (k ()))
    (fun _ k => exprCallSites acc (k ()))
    (fun _ _ k => exprCallSites acc (k ()))
    (fun _ _ k => exprCallSites acc k)
    (fun f _ bs _ k _ => exprCallSites (incCallSite acc f) (k (Tup.units bs)))
    (fun tbl _ bs _ _ k => exprCallSites (tbl.targets.foldl incCallSite acc) (k (Tup.units bs)))
    (fun _ _ bs _ k => exprCallSites acc (k (Tup.units bs)))
    (fun _ _ {ts} body k => exprCallSites (exprCallSites acc (body () ())) (k (Tup.units ts)))
    (fun _ t e => exprCallSites (exprCallSites acc t) e)
    (fun _ _ => acc) (fun _ => acc) (fun _ _ _ => acc) acc
    (fun {sig} bodies k =>
      exprCallSites (blocksCallSites acc (bodies (Tup.units sig))) (k (Tup.units sig)))
termination_by structural e

/-- Block-list companion of `exprCallSites`. -/
def blocksCallSites {rs : List Ty} (acc : List (Sym × Nat)) {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) : List (Sym × Nat) :=
  Blocks.casesOn (motive_2 := fun _ _ => List (Sym × Nat)) bs acc fun {ts} {_} b rest =>
    blocksCallSites (exprCallSites acc (b (Tup.units ts))) rest
termination_by structural bs
end

/-- Count static `.call` occurrences for every callee across a function list. -/
def fnsCallSites (fns : List Fn) : List (Sym × Nat) :=
  fns.foldl
    (fun acc fn =>
      exprCallSites acc (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)))
    []

mutual
/-- Count `.call` nodes in `Expr`. -/
def exprNumCalls {rs : List Ty} (e : Expr (fun _ => Unit) (fun _ => Unit) rs) : Nat :=
  Expr.casesOn (motive_1 := fun _ => Nat) e
    (fun {ts} _ k => exprNumCalls (k (Tup.units ts)))
    (fun _ k => exprNumCalls (k ()))
    (fun _ k => exprNumCalls (k ()))
    (fun _ _ k => exprNumCalls (k ()))
    (fun _ _ k => exprNumCalls k)
    (fun _ _ bs _ k _ => 1 + exprNumCalls (k (Tup.units bs)))
    (fun _ _ bs _ _ k => 1 + exprNumCalls (k (Tup.units bs)))
    (fun _ _ bs _ k => 1 + exprNumCalls (k (Tup.units bs)))
    (fun _ _ {ts} body k => exprNumCalls (body () ()) + exprNumCalls (k (Tup.units ts)))
    (fun _ t e => exprNumCalls t + exprNumCalls e)
    (fun _ _ => 0) (fun _ => 0) (fun _ _ _ => 0) 0
    (fun {sig} bodies k =>
      blocksNumCalls (bodies (Tup.units sig)) + exprNumCalls (k (Tup.units sig)))
termination_by structural e

/-- Block-list companion of `exprNumCalls`. -/
def blocksNumCalls {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) : Nat :=
  Blocks.casesOn (motive_2 := fun _ _ => Nat) bs 0 fun {ts} {_} b rest =>
    exprNumCalls (b (Tup.units ts)) + blocksNumCalls rest
termination_by structural bs
end

/-- True iff `fn` makes zero `.call`s (a leaf function). -/
def Fn.isLeaf (fn : Fn) : Bool :=
  exprNumCalls (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) == 0

/-- Total static `.call` count inside `fn`. -/
def Fn.numCalls (fn : Fn) : Nat :=
  exprNumCalls (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))

mutual
/-- True iff `Expr` contains a `.jump` targeting label ID `target`. -/
def exprJumpsTo (target : Nat) {rs : List Ty} (nl : Nat)
    (e : Expr (fun _ => Unit) (fun _ => Nat) rs) : Bool :=
  Expr.casesOn (motive_1 := fun _ => Bool) e
    (fun {ts} _ k => exprJumpsTo target nl (k (Tup.units ts)))
    (fun _ k => exprJumpsTo target nl (k ()))
    (fun _ k => exprJumpsTo target nl (k ()))
    (fun _ _ k => exprJumpsTo target nl (k ()))
    (fun _ _ k => exprJumpsTo target nl k)
    (fun _ _ bs _ k _ => exprJumpsTo target nl (k (Tup.units bs)))
    (fun _ _ bs _ _ k => exprJumpsTo target nl (k (Tup.units bs)))
    (fun _ _ bs _ k => exprJumpsTo target nl (k (Tup.units bs)))
    (fun _ _ {ts} _ k => exprJumpsTo target nl (k (Tup.units ts)))
    (fun _ t e => exprJumpsTo target nl t || exprJumpsTo target nl e)
    (fun j _ => j == target) (fun _ => false) (fun _ _ _ => false) false
    (fun {sig} bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      blocksJumpsTo target nl' (bodies ls) || exprJumpsTo target nl' (k ls))
termination_by structural e

/-- Block-list companion of `exprJumpsTo`. -/
def blocksJumpsTo (target : Nat) {rs : List Ty} (nl : Nat) {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Nat) rs sig) : Bool :=
  Blocks.casesOn (motive_2 := fun _ _ => Bool) bs false fun {ts} {_} b rest =>
    exprJumpsTo target nl (b (Tup.units ts)) || blocksJumpsTo target nl rest
termination_by structural bs
end

mutual
/-- Count self-jumping single-block loop `.group`s in `Expr`. -/
def exprLoopsAux {rs : List Ty} (nl : Nat)
    (e : Expr (fun _ => Unit) (fun _ => Nat) rs) : Nat :=
  Expr.casesOn (motive_1 := fun _ => Nat) e
    (fun {ts} _ k => exprLoopsAux nl (k (Tup.units ts)))
    (fun _ k => exprLoopsAux nl (k ()))
    (fun _ k => exprLoopsAux nl (k ()))
    (fun _ _ k => exprLoopsAux nl (k ()))
    (fun _ _ k => exprLoopsAux nl k)
    (fun _ _ bs _ k _ => exprLoopsAux nl (k (Tup.units bs)))
    (fun _ _ bs _ _ k => exprLoopsAux nl (k (Tup.units bs)))
    (fun _ _ bs _ k => exprLoopsAux nl (k (Tup.units bs)))
    (fun _ _ {ts} body k => exprLoopsAux 1 (body () 0) + exprLoopsAux nl (k (Tup.units ts)))
    (fun _ t e => exprLoopsAux nl t + exprLoopsAux nl e)
    (fun _ _ => 0) (fun _ => 0) (fun _ _ _ => 0) 0
    (fun {sig} bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      let bs := bodies ls
      let lp := List.casesOn sig 0 fun _ r =>
        List.casesOn r (if blocksJumpsTo nl nl' bs then 1 else 0) fun _ _ => 0
      lp + blocksLoopsAux nl' bs + exprLoopsAux nl' (k ls))
termination_by structural e

/-- Block-list companion of `exprLoopsAux`. -/
def blocksLoopsAux {rs : List Ty} (nl : Nat) {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Nat) rs sig) : Nat :=
  Blocks.casesOn (motive_2 := fun _ _ => Nat) bs 0 fun {ts} {_} b rest =>
    exprLoopsAux nl (b (Tup.units ts)) + blocksLoopsAux nl rest
termination_by structural bs
end

/-- Number of self-jumping loop `.group`s inside `fn`. -/
def Fn.numLoops (fn : Fn) : Nat :=
  exprLoopsAux 0 (fn.body (fun _ => Unit) (fun _ => Nat) (Tup.units fn.as))

mutual
/-- Accumulate static `.call` sites occurring inside self-jumping loop `.group`s. -/
def exprLoopSitesAux {rs : List Ty} (nl : Nat) (inLoop : Bool) (acc : List (Sym × Nat))
    (e : Expr (fun _ => Unit) (fun _ => Nat) rs) : List (Sym × Nat) :=
  Expr.casesOn (motive_1 := fun _ => List (Sym × Nat)) e
    (fun {ts} _ k => exprLoopSitesAux nl inLoop acc (k (Tup.units ts)))
    (fun _ k => exprLoopSitesAux nl inLoop acc (k ()))
    (fun _ k => exprLoopSitesAux nl inLoop acc (k ()))
    (fun _ _ k => exprLoopSitesAux nl inLoop acc (k ()))
    (fun _ _ k => exprLoopSitesAux nl inLoop acc k)
    (fun f _ bs _ k _ =>
      let acc' := if inLoop then incCallSite acc f else acc
      exprLoopSitesAux nl inLoop acc' (k (Tup.units bs)))
    (fun tbl _ bs _ _ k =>
      let acc' := if inLoop then tbl.targets.foldl incCallSite acc else acc
      exprLoopSitesAux nl inLoop acc' (k (Tup.units bs)))
    (fun _ _ bs _ k => exprLoopSitesAux nl inLoop acc (k (Tup.units bs)))
    (fun _ _ {ts} body k =>
      let acc1 := exprLoopSitesAux 1 inLoop acc (body () 0)
      exprLoopSitesAux nl inLoop acc1 (k (Tup.units ts)))
    (fun _ t e => exprLoopSitesAux nl inLoop (exprLoopSitesAux nl inLoop acc t) e)
    (fun _ _ => acc) (fun _ => acc) (fun _ _ _ => acc) acc
    (fun {sig} bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      let bs := bodies ls
      let isLp := List.casesOn sig false fun _ r =>
        List.casesOn r (blocksJumpsTo nl nl' bs) fun _ _ => false
      let acc1 := blocksLoopSitesAux nl' (inLoop || isLp) acc bs
      exprLoopSitesAux nl' inLoop acc1 (k ls))
termination_by structural e

/-- Block-list companion of `exprLoopSitesAux`. -/
def blocksLoopSitesAux {rs : List Ty} (nl : Nat) (inLoop : Bool) (acc : List (Sym × Nat))
    {sig : List (List Ty)} (bs : Blocks (fun _ => Unit) (fun _ => Nat) rs sig) :
    List (Sym × Nat) :=
  Blocks.casesOn (motive_2 := fun _ _ => List (Sym × Nat)) bs acc fun {ts} {_} b rest =>
    blocksLoopSitesAux nl inLoop (exprLoopSitesAux nl inLoop acc (b (Tup.units ts))) rest
termination_by structural bs
end

/-- Record the minimum transitive hop distance `d` from a loop-hot call site for `k`. -/
def setMinLoopDepth (xs : List (Sym × Nat)) (k : Sym) (d : Nat) : List (Sym × Nat) :=
  List.casesOn xs [(k, d)] fun sn rest =>
    if sn.1 == k then (sn.1, Nat.min sn.2 d) :: rest else sn :: setMinLoopDepth rest k d
termination_by structural xs

/-- Look up the minimum transitive hop distance from a loop (`none` if unreachable). -/
def lookupLoopDepth? (xs : List (Sym × Nat)) (k : Sym) : Option Nat :=
  List.casesOn xs none fun sn rest => if sn.1 == k then some sn.2 else lookupLoopDepth? rest k
termination_by structural xs

/-- Count static `.call` sites inside loops across `fns`, propagating loop-hotness
top-down across caller-before-callee `fns.reverse` up to `maxHops` callee hops. -/
def fnsLoopCallSitesBounded (maxHops : Nat) (fns : List Fn) : List (Sym × Nat) :=
  let step (st : List (Sym × Nat) × List (Sym × Nat)) (fn : Fn) :=
    let (acc, depths) := st
    let bodyLoop := fn.body (fun _ => Unit) (fun _ => Nat) (Tup.units fn.as)
    let direct := exprLoopSitesAux 0 false [] bodyLoop
    let acc1 := exprLoopSitesAux 0 false acc bodyLoop
    let depths1 := direct.foldl (fun dep (s, _) => setMinLoopDepth dep s 0) depths
    Option.casesOn (lookupLoopDepth? depths fn.name) (acc1, depths1) fun d =>
      if d < maxHops then
        let bodyCalls := fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)
        let callees := exprCallSites [] bodyCalls
        let acc2 := callees.foldl
          (fun a (s, _) => if lookupCallSite a s > 0 then a else incCallSite a s) acc1
        let depths2 := callees.foldl
          (fun dep (s, _) => setMinLoopDepth dep s (d + 1)) depths1
        (acc2, depths2)
      else (acc1, depths1)
  (fns.reverse.foldl step ([], [])).1

/-- Count static `.call` sites occurring inside loops across a function list,
propagating 1 transitive hop to direct callees of loop-hot functions. -/
def fnsLoopCallSites (fns : List Fn) : List (Sym × Nat) :=
  fnsLoopCallSitesBounded 1 fns

/-! ## Generic `W6-E` Size, Loop-Depth, and Register-Pressure Cost Model -/

/-- True iff `op` is a zero-cost register copy or width-truncation/zero-extension cast. -/
def isZeroCostInlOp {sig rs : List Ty} (code : OpCode sig rs) : Bool :=
  let f1 {α : Type} : α → Bool := fun _ => false
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  let f3 {α β γ : Type} : α → β → γ → Bool := fun _ _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    (fun _ => true) f1 f1 f1 f1 f1 f1 f1 f1 f2
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1
    (fun _ _ _ _ => false) f1 (fun _ _ _ => false)
    (fun _ _ => true) f2 (fun _ _ => true) f1 f1 f1 f1 f1
    f1 f1 f1 f1 f1 f1 f1 f1 f2 f2 (fun _ _ _ => false)
    f2 f1 f2 f2 false false false f2 f1 f2 f3 f3 f2 f2
    f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false)
    f2 f2 f2 f2 f2 f2 f1 f1

/-- Insert `x` into a deduplicated `Nat` list. -/
def inlNatAdd (x : Nat) (xs : List Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

/-- Left-to-right deduplicated union of two `Nat` lists. -/
def inlNatUnion (a b : List Nat) : List Nat :=
  b.foldl (fun acc x => inlNatAdd x acc) a

/-- Variable IDs (`Nat`) referenced in a single `Arg (fun _ => Nat) t`. -/
def inlArgVars {t : Ty} (a : Arg (fun _ => Nat) t) : List Nat :=
  Arg.casesOn a (fun i => [i]) fun _ => []

/-- Variable IDs (`Nat`) referenced across a `Tup (Arg (fun _ => Nat)) ts`. -/
def inlTupVars {ts : List Ty} : Tup (Arg (fun _ => Nat)) ts → List Nat :=
  List.casesOn (motive := fun s => Tup (Arg (fun _ => Nat)) s → List Nat) ts (fun _ => [])
    fun _ _ xs => inlNatUnion (inlArgVars xs.1) (inlTupVars xs.2)
termination_by structural ts

/-- Variable IDs (`Nat`) referenced by an `Op (fun _ => Nat) rs`. -/
def inlOpVars {rs : List Ty} (op : Op (fun _ => Nat) rs) : List Nat :=
  inlTupVars op.args

/-- Coalesce single-variable `.copy`/`.zext`/`.trunc` ops directly to their source variable ID. -/
def inlCoalesceVar? {ts : List Ty} (op : Op (fun _ => Nat) ts) :
    Option (Tup (fun _ => Nat) ts) :=
  let d1t : ∀ t, Tup (Arg (fun _ => Nat)) [t] → Option (Tup (fun _ => Nat) [t]) :=
    fun _ _ => none
  let d2t : ∀ t, Tup (Arg (fun _ => Nat)) [t, t] → Option (Tup (fun _ => Nat) [t]) :=
    fun _ _ => none
  let d1n : ∀ n, Tup (Arg (fun _ => Nat)) [Ty.bits n] →
      Option (Tup (fun _ => Nat) [Ty.bits n]) := fun _ _ => none
  let d2n : ∀ n, Tup (Arg (fun _ => Nat)) [Ty.bits n, Ty.bits n] →
      Option (Tup (fun _ => Nat) [Ty.bits n]) := fun _ _ => none
  let d3n : ∀ n, Tup (Arg (fun _ => Nat)) [Ty.bits n, Ty.bits n, Ty.bits n] →
      Option (Tup (fun _ => Nat) [Ty.bits n]) := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg (fun _ => Nat)) [t, t] → Option (Tup (fun _ => Nat) [t]) :=
    fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg (fun _ => Nat)) [Ty.bits n, Ty.bits n, Ty.bool] →
      Option (Tup (fun _ => Nat) [Ty.bits n, Ty.bool]) := fun _ _ => none
  let dMulw : ∀ n, Tup (Arg (fun _ => Nat)) [Ty.bits n, Ty.bits n] →
      Option (Tup (fun _ => Nat) [Ty.bits n, Ty.bits n]) := fun _ _ => none
  let var1 {u v : Ty} (xs : Tup (Arg (fun _ => Nat)) [u]) : Option (Tup (fun _ => Nat) [v]) :=
    Arg.casesOn xs.1 (fun src => some (src, ())) fun _ => none
  OpCode.casesOn (motive := fun s r _ => Tup (Arg (fun _ => Nat)) s → Option (Tup (fun _ => Nat) r))
    op.code
    (fun _ xs => var1 xs)
    d2t d2t d2t d1t d2t d2t d2t d1t (fun _ _ _ => none)
    d2t d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun _ _ _ _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ xs => var1 xs) (fun _ _ _ => none) (fun _ _ xs => var1 xs)
    (fun _ _ => none) dAddc dAddc dMulw dMulw d2n d2n d2n d2n d2n d2n d2n d2n
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
    d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t
    op.args

mutual
/-- Compact first-order control/dataflow skeleton reified in `O(N)` from PHOAS `Expr`
with zero-cost PHOAS `.copy`/`.zext`/`.trunc` variable coalescing. -/
inductive InlCNode where
  | step (cost : Nat) (nv : Nat) (uses : List Nat) (k : InlCNode)
  | call (f : Sym) (nv : Nat) (uses : List Nat) (k : InlCNode)
  | jnz (uses : List Nat) (tTriv eTriv : Bool) (t e : InlCNode)
  | jmp (j : Nat) (uses : List Nat)
  | term (cost : Nat) (uses : List Nat)
  | stack (nv : Nat) (body k : InlCNode)
  | grp (nv nl : Nat) (blocks : InlCBlocks) (k : InlCNode)

/-- Block-list companion of `InlCNode`. -/
inductive InlCBlocks where
  | nil
  | cons (lbl : Nat) (b : InlCNode) (bs : InlCBlocks)
end

/-- True if an `InlCNode` arm performs only straight-line steps before `.jmp` or `.term`. -/
def isTrivInlCNode (n : InlCNode) : Bool :=
  InlCNode.casesOn (motive_1 := fun _ => Bool) n
    (fun _ _ _ k => isTrivInlCNode k)
    (fun _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ => true) (fun _ _ => true)
    (fun _ _ _ => false) (fun _ _ _ _ => false)
termination_by structural n

/-- Number of blocks in an `InlCBlocks` list. -/
def inlCBlocksLen (bs : InlCBlocks) : Nat :=
  InlCBlocks.casesOn (motive_2 := fun _ => Nat) bs 0 fun _ _ rest => 1 + inlCBlocksLen rest
termination_by structural bs

mutual
/-- Reify a PHOAS `Expr` once in `O(N)` into an `InlCNode`, coalescing `.copy`, `.zext`,
and `.trunc` single-variable bindings directly at PHOAS binder instantiation time. -/
def toInlCNode {rs : List Ty} (nv nl : Nat)
    (e : Expr (fun _ => Nat) (fun _ => Nat) rs) : InlCNode :=
  Expr.casesOn (motive_1 := fun _ => InlCNode) e
    (fun {ts} op k =>
      Option.casesOn (inlCoalesceVar? op)
        (let c := if isZeroCostInlOp op.code then 0 else 1
         .step c nv (inlOpVars op) (toInlCNode (nv + ts.length) nl (k (Tup.levels ts nv))))
        fun vs => toInlCNode nv nl (k vs))
    (fun _ k => .step 1 nv [] (toInlCNode (nv + 1) nl (k nv)))
    (fun _ k => .step 1 nv [] (toInlCNode (nv + 1) nl (k nv)))
    (fun _ a k => .step 1 nv (inlArgVars a) (toInlCNode (nv + 1) nl (k nv)))
    (fun v a k => .step 1 nv (inlNatUnion (inlArgVars v) (inlArgVars a)) (toInlCNode nv nl k))
    (fun f _ bs args k _ =>
      .call f nv (inlTupVars args)
        (toInlCNode (nv + bs.length) nl (k (Tup.levels bs nv))))
    (fun _ _ bs idx args k =>
      .step 1 nv (inlNatUnion (inlArgVars idx) (inlTupVars args))
        (toInlCNode (nv + bs.length) nl (k (Tup.levels bs nv))))
    (fun fn _ bs args k =>
      .step 1 nv (inlNatUnion (inlArgVars fn) (inlTupVars args))
        (toInlCNode (nv + bs.length) nl (k (Tup.levels bs nv))))
    (fun _ _ {ts} body k =>
      .stack nv (toInlCNode (nv + 1) 1 (body nv 0))
        (toInlCNode (nv + ts.length) nl (k (Tup.levels ts nv))))
    (fun c t e =>
      let ct := toInlCNode nv nl t
      let ce := toInlCNode nv nl e
      .jnz (inlArgVars c) (isTrivInlCNode ct) (isTrivInlCNode ce) ct ce)
    (fun j args => .jmp j (inlTupVars args))
    (fun vs => .term 1 (inlTupVars vs))
    (fun _ _ vs => .term 1 (inlTupVars vs))
    (.term 1 [])
    (fun {sig} bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      .grp nv nl (toInlCBlocks nv nl nl' (bodies ls)) (toInlCNode nv nl' (k ls)))
termination_by structural e

/-- Block-list companion of `toInlCNode`. -/
def toInlCBlocks {rs : List Ty} (nv curLbl nl' : Nat) {sig : List (List Ty)}
    (bs : Blocks (fun _ => Nat) (fun _ => Nat) rs sig) : InlCBlocks :=
  Blocks.casesOn (motive_2 := fun _ _ => InlCBlocks) bs .nil fun {ts} {_} b rest =>
    .cons curLbl (toInlCNode (nv + ts.length) nl' (b (Tup.levels ts nv)))
      (toInlCBlocks nv (curLbl + 1) nl' rest)
termination_by structural bs
end

/-- Look up a `Nat`-keyed entry in an association list (`d` if absent). -/
def inlLookupNatMap {α : Type} (d : α) (xs : List (Nat × α)) (q : Nat) : α :=
  List.casesOn xs d fun kv rest => if kv.1 == q then kv.2 else inlLookupNatMap d rest q
termination_by structural xs

/-- Insert or overwrite a `Nat`-keyed entry in an association list. -/
def inlSetNatMap {α : Type} (xs : List (Nat × α)) (k : Nat) (v : α) : List (Nat × α) :=
  List.casesOn xs [(k, v)] fun kv rest =>
    if kv.1 == k then (k, v) :: rest else kv :: inlSetNatMap rest k v
termination_by structural xs

mutual
/-- Single `O(N)` bottom-up sweep updating scoped label reachability and header liveness. -/
def sweepInlCNode (lblReach lblLive : List (Nat × List Nat)) (n : InlCNode) :
    List Nat × List Nat × List (Nat × List Nat) × List (Nat × List Nat) :=
  let res := List Nat × List Nat × List (Nat × List Nat) × List (Nat × List Nat)
  InlCNode.casesOn (motive_1 := fun _ => res) n
    (fun _ nv uses k =>
      let (rk, lk, lr, ll) := sweepInlCNode lblReach lblLive k
      (rk, inlNatUnion (lk.filter (· < nv)) uses, lr, ll))
    (fun _ nv uses k =>
      let (rk, lk, lr, ll) := sweepInlCNode lblReach lblLive k
      (rk, inlNatUnion (lk.filter (· < nv)) uses, lr, ll))
    (fun uses _ _ t e =>
      let (rt, lt, lr1, ll1) := sweepInlCNode lblReach lblLive t
      let (re, le, lr2, ll2) := sweepInlCNode lr1 ll1 e
      (inlNatUnion rt re, inlNatUnion uses (inlNatUnion lt le), lr2, ll2))
    (fun j uses =>
      let rj := inlNatAdd j (inlLookupNatMap [] lblReach j)
      let lj := inlNatUnion uses (inlLookupNatMap [] lblLive j)
      (rj, lj, lblReach, lblLive))
    (fun _ uses => ([], uses, lblReach, lblLive))
    (fun nv body k =>
      let (_, lb, _, _) := sweepInlCNode [] [] body
      let (rk, lk, lr1, ll1) := sweepInlCNode lblReach lblLive k
      (rk, inlNatUnion (lb.filter (· < nv)) (lk.filter (· < nv)), lr1, ll1))
    (fun nv nl blocks k =>
      let nl' := nl + inlCBlocksLen blocks
      let (rk, lk, lr0, ll0) := sweepInlCNode lblReach lblLive k
      let (rBs, lBs, lr1, ll1) := sweepInlCBlocks nv nl' lr0 ll0 blocks
      ((inlNatUnion rk rBs).filter (· < nl), inlNatUnion lk lBs, lr1, ll1))
termination_by structural n

/-- Block-list companion of `sweepInlCNode`. -/
def sweepInlCBlocks (nv nl' : Nat) (lr ll : List (Nat × List Nat)) (bs : InlCBlocks) :
    List Nat × List Nat × List (Nat × List Nat) × List (Nat × List Nat) :=
  let res := List Nat × List Nat × List (Nat × List Nat) × List (Nat × List Nat)
  InlCBlocks.casesOn (motive_2 := fun _ => res) bs ([], [], lr, ll) fun lbl b rest =>
    let (rb, lb, lr1, ll1) := sweepInlCNode lr ll b
    let rbScoped := rb.filter (· < nl')
    let lbOuter := lb.filter (· < nv)
    let lr2 := inlSetNatMap lr1 lbl rbScoped
    let ll2 := inlSetNatMap ll1 lbl lbOuter
    let (rRest, lRest, lr3, ll3) := sweepInlCBlocks nv nl' lr2 ll2 rest
    (inlNatUnion rbScoped rRest, inlNatUnion lbOuter lRest, lr3, ll3)
termination_by structural bs
end

/-- Aggregated static call-edge summary for `(caller, callee)` inside one caller function. -/
structure InlCallEdge where
  callee : Sym
  count : Nat
  maxDepth : Nat
  maxLive : Nat
  allTriv : Bool

/-- Record one call-site observation `(f, d, lv, triv)` into an `InlCallEdge` list. -/
def addInlCallEdge (f : Sym) (d lv : Nat) (triv : Bool)
    (xs : List InlCallEdge) : List InlCallEdge :=
  List.casesOn xs [⟨f, 1, d, lv, triv⟩] fun e rest =>
    if e.callee == f then
      ⟨f, e.count + 1, Nat.max e.maxDepth d, Nat.max e.maxLive lv, e.allTriv && triv⟩ :: rest
    else e :: addInlCallEdge f d lv triv rest
termination_by structural xs

/-- Merge two `InlCallEdge` summaries across sibling control-flow subtrees. -/
def mergeInlCallEdges (a b : List InlCallEdge) : List InlCallEdge :=
  b.foldl (fun acc x =>
    Option.casesOn (acc.find? (fun y => y.callee == x.callee)) (acc ++ [x]) fun _ =>
      acc.map fun y =>
        if y.callee == x.callee then
          ⟨y.callee, y.count + x.count, Nat.max y.maxDepth x.maxDepth,
           Nat.max y.maxLive x.maxLive, y.allTriv && x.allTriv⟩
        else y) a

mutual
/-- Collect effective post-simplification instruction count, peak live GPR pressure, total
`.call` count, and per-callee `InlCallEdge` summaries in `O(N)`. -/
def collectInlCNode (loopLbls : List Nat) (lblReach lblLive : List (Nat × List Nat))
    (enclLoops : List Nat) (inTriv : Bool) (n : InlCNode) :
    List Nat × List Nat × Nat × Nat × Nat × List InlCallEdge :=
  let res := List Nat × List Nat × Nat × Nat × Nat × List InlCallEdge
  InlCNode.casesOn (motive_1 := fun _ => res) n
    (fun cost nv uses k =>
      let (rk, lk, szK, pkK, nCalls, csK) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops inTriv k
      let lkPre := lk.filter (· < nv)
      let lv0 := inlNatUnion lkPre uses
      (rk, lv0, cost + szK, Nat.max pkK (Nat.max lv0.length lk.length), nCalls, csK))
    (fun f nv uses k =>
      let (rk, lk, szK, pkK, nCalls, csK) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops inTriv k
      let lkPre := lk.filter (· < nv)
      let lv0 := inlNatUnion lkPre uses
      let activeLoops := enclLoops.filter (fun lp => rk.contains lp)
      let cs' := addInlCallEdge f activeLoops.length lkPre.length inTriv csK
      (rk, lv0, 2 + szK, Nat.max pkK (Nat.max lv0.length lk.length), nCalls + 1, cs'))
    (fun uses tTriv eTriv t e =>
      let (rt, lt, szT, pkT, ncT, csT) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops (inTriv || eTriv) t
      let (re, le, szE, pkE, ncE, csE) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops (inTriv || tTriv) e
      let lv0 := inlNatUnion uses (inlNatUnion lt le)
      (inlNatUnion rt re, lv0, 1 + szT + szE,
       Nat.max (Nat.max pkT pkE) lv0.length, ncT + ncE, mergeInlCallEdges csT csE))
    (fun j uses =>
      let rj := inlNatAdd j (inlLookupNatMap [] lblReach j)
      let lj := inlNatUnion uses (inlLookupNatMap [] lblLive j)
      let jmpCost := if loopLbls.contains j then 1 else 0
      (rj, lj, jmpCost, lj.length, 0, []))
    (fun cost uses => ([], uses, cost, uses.length, 0, []))
    (fun nv body k =>
      let (_, _, lr1, ll1) := sweepInlCNode [] [] body
      let (_, _, lr2, ll2) := sweepInlCNode lr1 ll1 body
      let bodyLoops :=
        lr2.foldl (fun acc (lbl, r) => if r.contains lbl then lbl :: acc else acc) []
      let (_, lb, szB, pkB, ncB, csB) := collectInlCNode bodyLoops lr2 ll2 [] false body
      let (rk, lk, szK, pkK, ncK, csK) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops inTriv k
      let lv0 := inlNatUnion (lb.filter (· < nv)) (lk.filter (· < nv))
      (rk, lv0, 1 + szB + szK, Nat.max (Nat.max pkB pkK) lv0.length,
       ncB + ncK, mergeInlCallEdges csB csK))
    (fun nv nl blocks k =>
      let (rk, lk, szK, pkK, ncK, csK) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops inTriv k
      let (rBs, lBs, szBs, pkBs, ncBs, csBs) :=
        collectInlCBlocks nv loopLbls lblReach lblLive enclLoops inTriv blocks
      let lv0 := inlNatUnion lk lBs
      ((inlNatUnion rk rBs).filter (· < nl), lv0, szK + szBs,
       Nat.max (Nat.max pkK pkBs) lv0.length, ncK + ncBs, mergeInlCallEdges csBs csK))
termination_by structural n

/-- Block-list companion of `collectInlCNode`. -/
def collectInlCBlocks (nv : Nat) (loopLbls : List Nat)
    (lblReach lblLive : List (Nat × List Nat)) (enclLoops : List Nat) (inTriv : Bool)
    (bs : InlCBlocks) : List Nat × List Nat × Nat × Nat × Nat × List InlCallEdge :=
  let res := List Nat × List Nat × Nat × Nat × Nat × List InlCallEdge
  InlCBlocks.casesOn (motive_2 := fun _ => res) bs ([], [], 0, 0, 0, []) fun lbl b rest =>
    let isLp := loopLbls.contains lbl
    let encl' := if isLp then lbl :: enclLoops else enclLoops
    let triv' := if isLp then false else inTriv
    let (rb, lb, szB, pkB, ncB, csB) :=
      collectInlCNode loopLbls lblReach lblLive encl' triv' b
    let lbOuter := lb.filter (· < nv)
    let (rRest, lRest, szRest, pkRest, ncRest, csRest) :=
      collectInlCBlocks nv loopLbls lblReach lblLive enclLoops inTriv rest
    (inlNatUnion rb rRest, inlNatUnion lbOuter lRest,
     (if isLp then 1 else 0) + szB + szRest, Nat.max pkB pkRest, ncB + ncRest,
     mergeInlCallEdges csB csRest)
termination_by structural bs
end

/-- Structural cost-model summary of a function `Fn`. -/
structure FnCostSummary where
  name : Sym
  effSize : Nat
  numLoops : Nat
  numCalls : Nat
  peakLive : Nat
  edges : List InlCallEdge

/-- Compute `FnCostSummary` in `O(N)` (reify once + 3 linear dataflow sweeps + 1 collect). -/
def Fn.costSummary (fn : Fn) : FnCostSummary :=
  let cn := toInlCNode fn.as.length 0
    (fn.body (fun _ => Nat) (fun _ => Nat) (Tup.levels fn.as 0))
  let (_, _, lr1, ll1) := sweepInlCNode [] [] cn
  let (_, _, lr2, ll2) := sweepInlCNode lr1 ll1 cn
  let (_, _, lr3, ll3) := sweepInlCNode lr2 ll2 cn
  let loopLbls := lr3.foldl (fun acc (lbl, r) => if r.contains lbl then lbl :: acc else acc) []
  let (_, _, effSz, pk, nCalls, cs) := collectInlCNode loopLbls lr3 ll3 [] false cn
  ⟨fn.name, effSz, loopLbls.length, nCalls, Nat.max pk fn.as.length, cs⟩

/-- Post-simplification effective IR size of `fn` (zero-cost copies/casts & join wrappers). -/
def Fn.effSize (fn : Fn) : Nat :=
  fn.costSummary.effSize

/-- Estimated peak simultaneously live GPR-class SSA values inside `fn`. -/
def Fn.estPeakLive (fn : Fn) : Nat :=
  fn.costSummary.peakLive

/-- Parameters of the `W6-E` generic size, loop-nesting, single-caller, and register-pressure
inline cost model (`0` per-symbol tables). -/
structure InlineCostModel where
  /-- Max effective size `Fn.effSize` eligible to enter the module candidate pool. -/
  maxCandEffSize : Nat := 240
  /-- Always-inline threshold (`effSize`) for loop-free leaves with `peakLive ≤ 7`. -/
  tinyLeafMax : Nat := 40
  /-- Always-inline threshold (`effSize`) for 1-loop fill/trim leaves (`peakLive ≤ 5`). -/
  tinyFillLoopMax : Nat := 20
  /-- Max non-leaf thin-wrapper `effSize` (`numCalls ≤ 2`, `numLoops = 0`, `maxLive ≤ 8`). -/
  thinWrapperMax : Nat := 30
  /-- Loop-free leaf `effSize` cap at cold sites (`d = 0`), single loops (`d = 1`), and deep
  nested loops (`d ≥ 2`). -/
  leafColdMax : Nat := 55
  leafLoop1Max : Nat := 115
  leafDeepMax : Nat := 140
  /-- Single-caller (`k == sites`) loop-free leaf `effSize` caps (`d = 0` vs `d ≥ 1`). -/
  singleCallerColdMax : Nat := 115
  singleCallerLoopMax : Nat := 180
  /-- Small 1-loop comparison/search leaf (`peakLive ≤ 8`) `effSize` cap in loops (`d ≥ 1`). -/
  smallLoopLeafMax : Nat := 45
  /-- Max combined `(callerLiveAcross + calleePeakLive)` GPR budget for loop-free leaves. -/
  maxNoLoopCombinedLive : Nat := 34
  /-- Max combined `(callerLiveAcross + calleePeakLive)` GPR budget for medium loop leaves. -/
  maxLoopCombinedLive : Nat := 22
  /-- Stricter combined GPR budget when `callee.effSize > 80` and `callee.numLoops ≥ 2`. -/
  maxMultiLoopCombinedLive : Nat := 19
  /-- Max net module-wide duplicated `effSize` `(sites - 1) * effSize` for loop-free leaves. -/
  maxNoLoopNetDup : Nat := 1200
  /-- Max net module-wide duplicated `effSize` for 1-loop comparison/search leaves. -/
  maxLoopLeafNetDup : Nat := 480
  /-- Max `callsInCaller * callee.numLoops` for multi-caller loop-containing callees. -/
  maxCallerLoopDup : Nat := 4
  /-- Default post-inline caller `effSize` cap (and elevated cap for tiny leaves). -/
  maxCallerCap : Nat := 1250
  tinyCallerCap : Nat := 2400
  deriving Inhabited

/-- Evaluate whether `callee` is profitable and register-pressure-safe to inline along `edge`
into `caller` given module-wide static call count `sites`. -/
def InlineCostModel.allowEdge (cm : InlineCostModel) (sites : Nat)
    (caller : FnCostSummary) (edge : InlCallEdge) (callee : FnCostSummary) : Bool :=
  let csz := callee.effSize
  let clp := callee.numLoops
  let isLeaf := callee.numCalls == 0
  let d := edge.maxDepth
  let k := edge.count
  let fsz := caller.effSize
  let netDup := (sites - 1) * csz
  let singleCaller := sites > 0 && k == sites && k ≤ 3
  let tinyLeaf :=
    clp == 0 && isLeaf && csz ≤ cm.tinyLeafMax && callee.peakLive ≤ 7 &&
    (d ≥ 1 || k * csz ≤ 360 || callee.peakLive ≤ 5)
  let tinyFillLoop :=
    clp == 1 && isLeaf && k * csz ≤ 360 &&
    ((csz ≤ cm.tinyFillLoopMax && callee.peakLive ≤ 7 && k ≤ cm.maxCallerLoopDup) ||
     (csz ≤ 24 && callee.peakLive ≤ 4 && caller.numLoops > 0 && k ≤ 8))
  if tinyLeaf then true
  else if tinyFillLoop then singleCaller || netDup ≤ 450
  else if !isLeaf then
    if callee.numCalls > 2 then false
    else if clp == 0 && csz ≤ cm.thinWrapperMax && edge.maxLive ≤ 8 &&
        (singleCaller || netDup ≤ 450) then true
    else if clp == 0 && singleCaller && k == 1 && d == 0 && caller.numLoops == 0 &&
        csz ≤ 65 && fsz + csz ≤ 180 then true
    else if singleCaller && k == 1 && d ≥ 2 && edge.maxLive ≤ 10 &&
        fsz ≤ 160 && csz ≤ 215 && fsz + csz ≤ 360 then true
    else false
  else if clp == 0 then
    let pressureOk :=
      (csz ≤ 45 && callee.peakLive ≤ 8) ||
      edge.maxLive + callee.peakLive ≤ cm.maxNoLoopCombinedLive
    let dupOk := singleCaller || netDup ≤ cm.maxNoLoopNetDup
    if !pressureOk || !dupOk then false
    else if singleCaller then
      if d ≥ 1 then csz ≤ cm.singleCallerLoopMax && fsz + k * csz ≤ 950
      else csz ≤ cm.singleCallerColdMax && fsz + k * csz ≤ 550
    else if sites ≤ 3 && netDup ≤ 240 && edge.maxLive ≤ 14 then
      csz ≤ 110 && fsz + k * csz ≤ 750
    else if d ≥ 2 then csz ≤ cm.leafDeepMax
    else if d == 1 then csz ≤ cm.leafLoop1Max
    else csz ≤ cm.leafColdMax && caller.numCalls ≤ 12
  else
    if !singleCaller && k * clp > cm.maxCallerLoopDup then false
    else if d == 0 && caller.numLoops == 0 && edge.allTriv && csz ≥ 25 then false
    else if clp == 1 && csz ≤ cm.smallLoopLeafMax && callee.peakLive ≤ 8 then
      if edge.maxLive + callee.peakLive > 30 then false
      else if d == 0 then csz ≤ 28 && k ≤ 3 && (singleCaller || netDup ≤ 350)
      else singleCaller || netDup ≤ cm.maxLoopLeafNetDup
    else if clp == 1 && d ≥ 1 && callee.peakLive ≤ 11 && edge.maxLive ≤ 14 &&
        edge.maxLive + callee.peakLive ≤ 25 then
      if singleCaller then csz ≤ 140 && fsz + k * csz ≤ 750
      else sites ≤ 2 && csz ≤ 170 && netDup ≤ 200 && fsz + k * csz ≤ 700
    else if singleCaller && k == 1 && d ≥ 1 && clp ≤ 4 && csz ≤ 140 &&
        callee.peakLive ≤ 15 && edge.maxLive ≤ 22 && fsz + csz ≤ 520 then true
    else
      let gprCap :=
        if csz > 80 && clp ≥ 2 then cm.maxMultiLoopCombinedLive else cm.maxLoopCombinedLive
      if callee.peakLive > 14 || edge.maxLive + callee.peakLive > gprCap then false
      else if d == 0 then
        singleCaller && k == 1 && clp ≤ 2 && csz ≤ 65 && fsz + csz ≤ 200
      else if singleCaller && k == 1 then
        csz ≤ 160 && clp ≤ 4 && fsz + csz ≤ 520
      else if d ≥ 1 && sites ≤ 2 && k == 1 && clp ≤ 4 && csz ≤ 140 &&
          callee.peakLive ≤ 10 && fsz + csz ≤ 900 then true
      else
        clp ≤ 2 && csz ≤ 80 && (singleCaller || netDup ≤ 360) && fsz ≤ 480

/-- Insert a `FnCostSummary` ascending by `effSize`. -/
def insertSummaryByEff (p : FnCostSummary) (xs : List FnCostSummary) : List FnCostSummary :=
  List.casesOn xs [p] fun q qs =>
    if p.effSize ≤ q.effSize then p :: q :: qs else q :: insertSummaryByEff p qs
termination_by structural xs

/-- Sort `FnCostSummary` entries ascending by `effSize`. -/
def sortSummariesByEff (xs : List FnCostSummary) : List FnCostSummary :=
  List.casesOn xs [] fun p ps => insertSummaryByEff p (sortSummariesByEff ps)
termination_by structural xs

/-- Select eligible callee names for `fn` under `cm : InlineCostModel` and `siteCounts`. -/
def selectCandsGenericNames (cm : InlineCostModel) (keepOutOfLine : List String)
    (siteCounts : List (Sym × Nat)) (cands : List Fn) (fn : Fn) : List Sym :=
  let caller := fn.costSummary
  let baseCap :=
    if caller.effSize + 180 > cm.maxCallerCap then caller.effSize + 180 else cm.maxCallerCap
  let elig := caller.edges.filterMap fun edge =>
    if keepOutOfLine.contains edge.callee then none
    else
      Option.casesOn (cands.find? (fun c => c.name == edge.callee)) none fun cFn =>
        let cal := cFn.costSummary
        let sites := lookupCallSite siteCounts cal.name
        if cm.allowEdge sites caller edge cal then some cal else none
  let sorted := sortSummariesByEff elig
  let (_, chosen) := sorted.foldl (fun (curSz, acc) cal =>
    let k := Option.casesOn (caller.edges.find? (fun e => e.callee == cal.name)) 1 (·.count)
    let tiny :=
      (cal.numLoops == 0 && cal.numCalls == 0 && cal.effSize ≤ cm.tinyLeafMax) ||
      (cal.numLoops == 1 && cal.numCalls == 0 &&
        (cal.effSize ≤ cm.tinyFillLoopMax || (cal.effSize ≤ 24 && cal.peakLive ≤ 4)))
    let cap := if tiny then Nat.max baseCap cm.tinyCallerCap else baseCap
    let nextSz := curSz + k * cal.effSize
    if nextSz ≤ cap then (nextSz, acc ++ [cal.name])
    else (curSz, acc)
  ) (caller.effSize, [])
  chosen

/-- Policy controlling per-callee size budgets, leaf/single-site elevation, structural caps,
caller caps, and optional explicit out-of-line exclusions. -/
structure InlinePolicy where
  /-- Base IR node-count budget per callee symbol. -/
  budget : Sym → Nat := fun _ => 40
  /-- Elevated node-count cap for call-free (leaf) callees (`0` off). -/
  leafMax : Nat := 0
  /-- Elevated node-count cap when a callee has exactly 1 static call site (`0` off). -/
  singleSiteMax : Nat := 0
  /-- Maximum post-inline caller IR node count allowed when inlining callees (`0` uncapped). -/
  maxCallerSize : Nat := 0
  /-- Max `.call` count inside a candidate exceeding base `budget` (`0` uncapped). -/
  maxCalleeCalls : Nat := 0
  /-- Max self-jumping loops inside a candidate exceeding base `budget` (`none` uncapped). -/
  maxCalleeLoops : Option Nat := none
  /-- Max total duplicated nodes `sites * fn.size` for candidates `> budget` (`0` uncapped). -/
  maxTotalDup : Nat := 0
  /-- Elevated total duplicated node cap for loop-free leaf callees when site counts are
  collected (`maxTotalDup > 0` or `singleSiteMax > 0`; `0` uses `maxTotalDup`). -/
  leafNoLoopMaxDup : Nat := 0
  /-- Require ≥ 1 loop-nest call site for candidates exceeding base `budget`. -/
  requireLoopSite : Bool := false
  /-- Max `.call` count in a caller allowed to inline elevated callees (`0` uncapped). -/
  maxCallerCalls : Nat := 0
  /-- Loop-free callee size cap allowed even when caller exceeds `maxCallerCalls` (`0` off). -/
  exemptNoLoopMax : Nat := 0
  /-- Max `callsInCaller * callee.numLoops` per `(caller, callee)` pair (`0` uncapped). -/
  maxCallerLoopDup : Nat := 0
  /-- Minimum callee size eligible for cold single-sided guard exclusion. -/
  coldLoopGuardMin : Nat := 20
  /-- In loop-free callers, block loop callees up to this size when all sites sit behind
  trivial `.jump`/`.ret` `.jnz` guards (`0` off). -/
  coldLoopGuardMax : Nat := 0
  /-- Optional caller-supplied callee symbols that stay out-of-line. -/
  keepOutOfLine : List String := []
  /-- Optional callee-level `FnInlineAttr` table resolved below call-site `InlineHint` and above
  size/cost heuristics. -/
  fnAttrs : FnInlineAttrs := []
  /-- Internal cache of callee symbols targeted by `.inline` / `.alwaysInline` call sites so
  positive call-site hints can override `FnInlineAttr.noinline` / `.cold` or callee budgets. -/
  posHintTargets : List Sym := []
  /-- Optional `W6-E` size, loop-depth, single-caller, and GPR-pressure cost model. -/
  costModel? : Option InlineCostModel := none

/-- Constant-budget policy matching the legacy `maxSize : Nat` threshold. -/
def InlinePolicy.const (maxSize : Nat := 40) : InlinePolicy :=
  { budget := fun _ => maxSize }

/-- Generic `W6-E` multi-C0 inline policy backed by `InlineCostModel` (`0` per-symbol tables). -/
def InlinePolicy.generic (cm : InlineCostModel := {}) : InlinePolicy :=
  { singleSiteMax := cm.maxCandEffSize
    maxCallerSize := cm.maxCallerCap
    costModel? := some cm }

/-- Tuned general `b5` inline policy: combines loop-free leaf/hot-helper elevation with
multi-call loop duplication and cold single-sided slow-path guard caps under a `660`-node
caller budget. -/
def InlinePolicy.b5 : InlinePolicy :=
  { budget := fun _ => 40
    leafMax := 115
    singleSiteMax := 190
    maxCallerSize := 660
    maxCalleeCalls := 2
    maxCalleeLoops := some 2
    maxTotalDup := 450
    leafNoLoopMaxDup := 800
    requireLoopSite := true
    maxCallerCalls := 6
    exemptNoLoopMax := 190
    maxCallerLoopDup := 4
    coldLoopGuardMax := 50
    keepOutOfLine := [] }

/-- Effective size budget for `sym` given its static call-site count `sites` and leaf flag. -/
def InlinePolicy.effectiveBudget (policy : InlinePolicy) (sites : Nat) (isLeaf : Bool)
    (sym : Sym) : Nat :=
  if policy.keepOutOfLine.contains sym then 0
  else
    let base := policy.budget sym
    let withLeaf := if policy.leafMax > 0 && isLeaf then Nat.max base policy.leafMax else base
    if policy.singleSiteMax > 0 && sites == 1 then
      Nat.max withLeaf policy.singleSiteMax
    else
      withLeaf

/-- True iff `fn` satisfies `policy`'s structural predicates for elevated (`> budget`) callees. -/
def InlinePolicy.structuralOk (policy : InlinePolicy) (sites loopSites sz : Nat)
    (fn : Fn) : Bool :=
  let base := policy.budget fn.name
  if sz ≤ base then true
  else
    let dupCap :=
      if fn.isLeaf && fn.numLoops == 0 then
        Nat.max policy.maxTotalDup policy.leafNoLoopMaxDup
      else policy.maxTotalDup
    (policy.maxCalleeCalls == 0 || fn.numCalls ≤ policy.maxCalleeCalls) &&
    (Option.casesOn policy.maxCalleeLoops true fun cap => fn.numLoops ≤ cap) &&
    (dupCap == 0 || sites * sz ≤ dupCap) &&
    (!policy.requireLoopSite || loopSites > 0)

mutual
/-- Collect `(callee, hint)` pairs across all `.call` sites of an `Expr` in DFS preorder. -/
def exprCallSiteHints {rs : List Ty} :
    Expr (fun _ => Unit) (fun _ => Unit) rs → List (Sym × InlineHint)
  | .let_ _ k => exprCallSiteHints (k (Tup.units _))
  | .roAddr _ k => exprCallSiteHints (k ())
  | .fnAddr _ k => exprCallSiteHints (k ())
  | .load _ _ k => exprCallSiteHints (k ())
  | .store _ _ k => exprCallSiteHints k
  | .call f (bs := bs) (hint := h) _ k =>
      (f, h) :: exprCallSiteHints (k (Tup.units bs))
  | .callTable _ (bs := bs) _ _ k => exprCallSiteHints (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => exprCallSiteHints (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      exprCallSiteHints (body () ()) ++ exprCallSiteHints (k (Tup.units ts))
  | .jnz _ t e => exprCallSiteHints t ++ exprCallSiteHints e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => []
  | .group (sig := sig) bodies k =>
      blocksCallSiteHints (bodies (Tup.units sig)) ++
        exprCallSiteHints (k (Tup.units sig))

/-- Block-list companion of `exprCallSiteHints`. -/
def blocksCallSiteHints {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig →
    List (Sym × InlineHint)
  | _, .nil => []
  | _, .cons b bs =>
      exprCallSiteHints (b (Tup.units _)) ++ blocksCallSiteHints bs
end

/-- Collect `(callee, hint)` pairs across all `.call` sites of `fn` in DFS preorder. -/
def fnCallSiteHints (fn : Fn) : List (Sym × InlineHint) :=
  exprCallSiteHints (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))

/-- Callee symbols targeted by at least one `.inline` or `.alwaysInline` call site in `fns`. -/
def fnsPositiveHintTargets (fns : List Fn) : List Sym :=
  fns.flatMap fun fn =>
    (fnCallSiteHints fn).filterMap fun (cal, h) =>
      if h == .inline || h == .alwaysInline then some cal else none

/-- Base heuristic/attribute candidate eligibility (ignoring `posHintTargets` retention). -/
def inlineCandidateBaseOkPolicy (policy : InlinePolicy) (sites loopSites : Nat) (fn : Fn) :
    Bool :=
  let okKeep := !policy.keepOutOfLine.contains fn.name
  FnInlineAttr.casesOn (lookupFnInlineAttr policy.fnAttrs fn.name)
    (Option.casesOn policy.costModel?
      (let sz := fn.size
       okKeep && policy.structuralOk sites loopSites sz fn &&
         Nat.ble sz (policy.effectiveBudget sites fn.isLeaf fn.name))
      fun cm => okKeep && Nat.ble fn.effSize cm.maxCandEffSize)
    okKeep false okKeep false

/-- True iff `fn` passes `checkCallsOk` and either satisfies `inlineCandidateBaseOkPolicy` or is
retained for a positive `.inline`/`.alwaysInline` call-site override in `posHintTargets`. -/
def inlineCandidateOkPolicy (policy : InlinePolicy) (sites loopSites : Nat)
    (allowed : List SigEntry) (exits : List Sym) (fn : Fn) : Bool :=
  fn.stackBodiesNoRet && fn.checkCallsOk allowed exits &&
    (policy.posHintTargets.contains fn.name ||
      inlineCandidateBaseOkPolicy policy sites loopSites fn)

/-- Keep only candidates actually called in `callerCalls`, caching each candidate's `Fn.size`
once and gating `> budget` candidates by `allowElevated`. -/
def filterRelevantCands (callerCalls : List (Sym × Nat)) (allowElevated : Bool)
    (budget : Sym → Nat) (xs : List Fn) : List (Fn × Nat) :=
  List.casesOn xs [] fun c cs =>
    let rest := filterRelevantCands callerCalls allowElevated budget cs
    if lookupCallSite callerCalls c.name == 0 then rest
    else
      let sz := c.size
      if allowElevated || sz ≤ budget c.name then (c, sz) :: rest else rest
termination_by structural xs

/-- Insert `(fn, sz)` into a list sorted ascending by cached size `sz`. -/
def insertPairBySize (p : Fn × Nat) (xs : List (Fn × Nat)) : List (Fn × Nat) :=
  List.casesOn xs [p] fun q qs =>
    if p.2 ≤ q.2 then p :: q :: qs else q :: insertPairBySize p qs
termination_by structural xs

/-- Sort `(fn, sz)` pairs ascending by cached `sz` so smallest callees fit first. -/
def sortPairsBySize (xs : List (Fn × Nat)) : List (Fn × Nat) :=
  List.casesOn xs [] fun p ps => insertPairBySize p (sortPairsBySize ps)
termination_by structural xs

/-- Greedily filter cached `(callee, sz)` pairs so `curSz + ∑ (k * sz) ≤ maxSz`. -/
def selectCandsAux (callerCalls : List (Sym × Nat)) (maxSz : Nat)
    (curSz : Nat) (xs : List (Fn × Nat)) : List Fn :=
  List.casesOn xs [] fun p cs =>
    let k := lookupCallSite callerCalls p.1.name
    let add := k * p.2
    if curSz + add ≤ maxSz then
      p.1 :: selectCandsAux callerCalls maxSz (curSz + add) cs
    else
      selectCandsAux callerCalls maxSz curSz cs
termination_by structural xs

/-- True if a branch arm contains only pure `let_` bindings before `.jump` or `.ret`. -/
def isTrivialArm {L : List Ty → Type} {rs : List Ty} (e : Expr (fun _ => Unit) L rs) : Bool :=
  Expr.casesOn (motive_1 := fun _ => Bool) e
    (fun {ts} _ k => isTrivialArm (k (Tup.units ts)))
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ => true) (fun _ => true) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural e

mutual
/-- Collect `(callee, inTrivialSiblingGuard)` pairs across all call sites of an `Expr`. -/
def exprTrivGuardCalls {rs : List Ty} (nl : Nat) (inTriv : Bool)
    (e : Expr (fun _ => Unit) (fun _ => Nat) rs) : List (Sym × Bool) :=
  Expr.casesOn (motive_1 := fun _ => List (Sym × Bool)) e
    (fun {ts} _ k => exprTrivGuardCalls nl inTriv (k (Tup.units ts)))
    (fun _ k => exprTrivGuardCalls nl inTriv (k ()))
    (fun _ k => exprTrivGuardCalls nl inTriv (k ()))
    (fun _ _ k => exprTrivGuardCalls nl inTriv (k ()))
    (fun _ _ k => exprTrivGuardCalls nl inTriv k)
    (fun f _ bs _ k _ => (f, inTriv) :: exprTrivGuardCalls nl inTriv (k (Tup.units bs)))
    (fun tbl _ bs _ _ k =>
      tbl.targets.map (fun f => (f, inTriv)) ++ exprTrivGuardCalls nl inTriv (k (Tup.units bs)))
    (fun _ _ bs _ k => exprTrivGuardCalls nl inTriv (k (Tup.units bs)))
    (fun _ _ {ts} body k =>
      exprTrivGuardCalls 1 inTriv (body () 0) ++
        exprTrivGuardCalls nl inTriv (k (Tup.units ts)))
    (fun _ t e =>
      exprTrivGuardCalls nl (inTriv || isTrivialArm e) t ++
        exprTrivGuardCalls nl (inTriv || isTrivialArm t) e)
    (fun _ _ => []) (fun _ => []) (fun _ _ _ => []) []
    (fun {sig} bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      blocksTrivGuardCalls nl' inTriv (bodies ls) ++ exprTrivGuardCalls nl' inTriv (k ls))
termination_by structural e

/-- Collect `(callee, inTrivialSiblingGuard)` pairs across all blocks of a `Blocks`. -/
def blocksTrivGuardCalls {rs : List Ty} (nl : Nat) (inTriv : Bool) {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Nat) rs sig) : List (Sym × Bool) :=
  Blocks.casesOn (motive_2 := fun _ _ => List (Sym × Bool)) bs [] fun {ts} {_} b rest =>
    exprTrivGuardCalls nl inTriv (b (Tup.units ts)) ++ blocksTrivGuardCalls nl inTriv rest
termination_by structural bs
end

/-- Compute `(effAllow, effBudget, initCallerSz, maxCallerSz)` for caller `fn`, supporting both
legacy `InlinePolicy` gates and `policy.costModel?` (`InlineCostModel`). -/
def callerEffectiveGates (policy : InlinePolicy) (siteCounts : List (Sym × Nat))
    (callerCalls : List (Sym × Nat)) (cands : List Fn) (fn : Fn) :
    Bool × (Sym → Nat) × Nat × Nat :=
  Option.casesOn policy.costModel?
    (let callerNCalls := callerCalls.foldl (fun a p => a + p.2) 0
     let allowElevated := policy.maxCallerCalls == 0 || callerNCalls ≤ policy.maxCallerCalls
     let useGates :=
       policy.maxCallerLoopDup > 0 || policy.coldLoopGuardMax > 0 ||
         policy.exemptNoLoopMax > 0
     let effAllow := if useGates then false else allowElevated
     let effBudget : Sym → Nat :=
       if !useGates then policy.budget
       else
         let callerLoops := fn.numLoops
         let trivCalls :=
           if policy.coldLoopGuardMax > 0 && callerLoops == 0 then
             exprTrivGuardCalls 0 false
               (fn.body (fun _ => Unit) (fun _ => Nat) (Tup.units fn.as))
           else []
         fun s =>
           Option.casesOn (cands.find? (fun c => c.name == s)) (policy.budget s) fun c =>
             let k := lookupCallSite callerCalls s
             let csz := c.size
             let clp := c.numLoops
             let lpDupFail :=
               policy.maxCallerLoopDup > 0 && clp > 0 &&
                 k * clp > policy.maxCallerLoopDup
             let coldGuardFail :=
               policy.coldLoopGuardMax > 0 && callerLoops == 0 && clp > 0 &&
                 csz ≥ policy.coldLoopGuardMin && csz ≤ policy.coldLoopGuardMax &&
                 trivCalls.any (fun p => p.1 == s) &&
                 trivCalls.all (fun p => p.1 != s || p.2)
             if lpDupFail || coldGuardFail then 0
             else if allowElevated || (policy.exemptNoLoopMax > 0 && clp == 0 &&
                 csz ≤ policy.exemptNoLoopMax) then
               Nat.max (policy.budget s) csz
             else policy.budget s
     (effAllow, effBudget, fn.size, policy.maxCallerSize))
    fun cm =>
      let chosen := selectCandsGenericNames cm policy.keepOutOfLine siteCounts cands fn
      let b : Sym → Nat := fun s =>
        if chosen.contains s then
          Option.casesOn (cands.find? (fun c => c.name == s)) 0 (·.size)
        else 0
      let totRaw := cands.foldl
        (fun acc c =>
          if chosen.contains c.name then acc + lookupCallSite callerCalls c.name * c.size
          else acc)
        1
      (false, b, 0, totRaw)

/-- Filter `cands` for caller `fn` using `policy`, module-wide `siteCounts` / `loopCounts`, and
the 3-level precedence lattice (call-site `InlineHint` > callee `FnInlineAttr` > `policy`
heuristic). -/
def selectCandsForCallerWithSites (policy : InlinePolicy) (siteCounts : List (Sym × Nat))
    (cands : List Fn) (fn : Fn) (loopCounts : List (Sym × Nat) := []) : List Fn :=
  let siteHints := fnCallSiteHints fn
  let hasExplicitSiteHints := siteHints.any fun (_, h) => h != .auto
  if policy.maxCallerSize == 0 && policy.maxCallerCalls == 0 && policy.costModel?.isNone &&
      policy.fnAttrs.isEmpty && policy.posHintTargets.isEmpty && !hasExplicitSiteHints then
    cands
  else
    let activeHints := siteHints.filter fun (_, h) => h != .noinline
    let isForced (c : Fn) : Bool :=
      let hs := activeHints.filter fun (nm, _) => nm == c.name
      !hs.isEmpty &&
        (hs.any (fun (_, h) => h == .alwaysInline) ||
          (!policy.keepOutOfLine.contains c.name &&
            lookupFnInlineAttr policy.fnAttrs c.name == .alwaysInline))
    let forced := cands.filter isForced
    let remCands := cands.filter fun c => !isForced c &&
      (let hs := activeHints.filter fun (nm, _) => nm == c.name
       !hs.isEmpty &&
       (hs.any (fun (_, h) => h == .inline) ||
         inlineCandidateBaseOkPolicy policy (lookupCallSite siteCounts c.name)
           (lookupCallSite loopCounts c.name) c))
    let callerCalls :=
      exprCallSites [] (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))
    let g := callerEffectiveGates policy siteCounts callerCalls remCands fn
    let boostHintBudget : Sym → Nat := fun s =>
      let hasPosSite := activeHints.any fun (nm, h) => nm == s && h == .inline
      let hasPosAttr :=
        !policy.keepOutOfLine.contains s &&
        lookupFnInlineAttr policy.fnAttrs s == .inline
      if hasPosSite || hasPosAttr then
        Option.casesOn (remCands.find? (fun c => c.name == s)) (g.2.1 s) fun c =>
          Nat.max (g.2.1 s) c.size
      else g.2.1 s
    let rel := filterRelevantCands callerCalls g.1 boostHintBudget remCands
    let budgeted :=
      if g.2.2.2 == 0 then rel.map Prod.fst
      else
        let forcedAdd := forced.foldl
          (fun acc c => acc + lookupCallSite callerCalls c.name * c.size) 0
        let initSz := g.2.2.1 + forcedAdd
        if initSz > g.2.2.2 then []
        else selectCandsAux callerCalls g.2.2.2 initSz (sortPairsBySize rel)
    forced ++ budgeted

/-- Filter `cands` for caller `fn` according to `policy` (without module-wide `siteCounts`). -/
def selectCandsForCaller (policy : InlinePolicy) (cands : List Fn) (fn : Fn) : List Fn :=
  selectCandsForCallerWithSites policy [] cands fn

/-- Incrementally inline prior eligible callees across a callee-first function list under
`policy` and precomputed `(siteCounts, loopCounts)`, preserving function order and sigs. -/
def inlineFnsPolicy (policy : InlinePolicy) (siteCounts loopCounts : List (Sym × Nat))
    (extSigs : List SigEntry) (exits : List Sym)
    (seenSigs : List SigEntry) (cands : List Fn) (fns : List Fn) : List Fn :=
  List.casesOn fns [] fun fn rest =>
    let candsFn := selectCandsForCallerWithSites policy siteCounts cands fn loopCounts
    let fn' := fn.inline candsFn
    let allowed := seenSigs ++ extSigs
    let sites := lookupCallSite siteCounts fn'.name
    let loopSites := lookupCallSite loopCounts fn'.name
    let cands' :=
      if inlineCandidateOkPolicy policy sites loopSites allowed exits fn' then
        fn' :: cands
      else
        cands
    fn' :: inlineFnsPolicy policy siteCounts loopCounts extSigs exits
      (seenSigs ++ [fn.sig]) cands' rest
termination_by structural fns

/-- Attach `fnsPositiveHintTargets fns` onto `policy.posHintTargets` when `fns` contains any
positive `.inline` or `.alwaysInline` call-site override. -/
def InlinePolicy.withModuleHints (policy : InlinePolicy) (fns : List Fn) : InlinePolicy :=
  let posTargets := fnsPositiveHintTargets fns
  if posTargets.isEmpty then policy
  else { policy with posHintTargets := posTargets ++ policy.posHintTargets }

/-- Run acyclic policy-driven inlining on `M`, preserving function order, signatures,
`externs`, `exits`, `sigs`, and `namesNodup`. -/
def Module.inlinePolicy (M : Module) (policy : InlinePolicy := {}) : Module :=
  let policy' := policy.withModuleHints M.fns
  let needSites := policy'.singleSiteMax > 0 || policy'.maxTotalDup > 0
  let siteCounts := if needSites then fnsCallSites M.fns else []
  let loopCounts := if policy'.requireLoopSite then fnsLoopCallSites M.fns else []
  { M with
    fns := inlineFnsPolicy policy' siteCounts loopCounts
      (M.externs.map Extern.sig) M.exits [] [] M.fns }

/-- True iff `fn` has body size `≤ maxSize` and only calls/exits within `(allowed, exits)`. -/
def inlineCandidateOk (maxSize : Nat) (allowed : List SigEntry) (exits : List Sym)
    (fn : Fn) : Bool :=
  fn.stackBodiesNoRet && Nat.ble fn.size maxSize && fn.checkCallsOk allowed exits

/-- Run acyclic small-callee inlining on `M` with node-size threshold `maxSize` (default `40`),
preserving function order, signatures, `externs`, `exits`, `sigs`, and `namesNodup`. -/
def Module.inline (M : Module) (maxSize : Nat := 40) : Module :=
  M.inlinePolicy (InlinePolicy.const maxSize)

end LeanQbe.T
