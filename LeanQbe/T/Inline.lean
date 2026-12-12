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

@[expose] public section

namespace LeanQbe.T

/-! ## IR size measurement -/

mutual
/-- Count IR nodes of a unit-erased expression (`0`-cost PHOAS traversal). -/
def exprSize {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → Nat
  | .let_ _ k => 1 + exprSize (k (Tup.units _))
  | .roAddr _ k => 1 + exprSize (k ())
  | .fnAddr _ k => 1 + exprSize (k ())
  | .load _ _ k => 1 + exprSize (k ())
  | .store _ _ k => 1 + exprSize k
  | .call _ (bs := bs) _ k _ => 1 + exprSize (k (Tup.units bs))
  | .callTable _ (bs := bs) _ _ k => 1 + exprSize (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => 1 + exprSize (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      1 + exprSize (body () ()) + exprSize (k (Tup.units ts))
  | .jnz _ t e => 1 + exprSize t + exprSize e
  | .jump _ _ => 1
  | .ret _ => 1
  | .exit _ _ => 1
  | .hlt => 1
  | .group (sig := sig) bodies k =>
      1 + blocksSize (bodies (Tup.units sig)) + exprSize (k (Tup.units sig))

/-- Count IR nodes across a block list. -/
def blocksSize {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => exprSize (b (Tup.units _)) + blocksSize bs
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
def spliceNoRet {V : Ty → Type} {L : List Ty → Type} {calleeRs callerRs : List Ty} :
    Expr (Arg V) L calleeRs → Expr V L callerRs
  | .let_ op k => .let_ (flattenOp op) fun xs => spliceNoRet (k (toArgTup xs))
  | .roAddr sym k => .roAddr sym fun p => spliceNoRet (k (.var p))
  | .fnAddr sym k => .fnAddr sym fun p => spliceNoRet (k (.var p))
  | .load t a k => .load t (flattenArg a) fun v => spliceNoRet (k (.var v))
  | .store v a k => .store (flattenArg v) (flattenArg a) (spliceNoRet k)
  | .call f (hint := h) args k =>
      .call f (hint := h) (flattenArgs args) fun xs => spliceNoRet (k (toArgTup xs))
  | .callTable tbl idx args k =>
      .callTable tbl (flattenArg idx) (flattenArgs args) fun xs =>
        spliceNoRet (k (toArgTup xs))
  | .callInd fn args k =>
      .callInd (flattenArg fn) (flattenArgs args) fun xs =>
        spliceNoRet (k (toArgTup xs))
  | .stackalloc size align body k =>
      .stackalloc size align
        (fun p d => spliceNoRet (body (.var p) d))
        (fun xs => spliceNoRet (k (toArgTup xs)))
  | .jnz c t e => .jnz (flattenArg c) (spliceNoRet t) (spliceNoRet e)
  | .jump j args => .jump j (flattenArgs args)
  | .ret _ => .hlt
  | .exit f args => .exit f (flattenArgs args)
  | .hlt => .hlt
  | .group bodies k =>
      .group (fun Js => spliceNoRetB (bodies Js)) (fun Js => spliceNoRet (k Js))

/-- Block-list companion of `spliceNoRet`. -/
def spliceNoRetB {V : Ty → Type} {L : List Ty → Type} {calleeRs callerRs : List Ty} :
    {sig : List (List Ty)} → Blocks (Arg V) L calleeRs sig → Blocks V L callerRs sig
  | _, .nil => .nil
  | _, .cons b bs =>
      .cons (fun xs => spliceNoRet (b (toArgTup xs))) (spliceNoRetB bs)
end

mutual
/-- Splice a callee body instantiated at `Arg V` and caller label type `L` into a caller
returning `callerRs`, turning every `.ret vs` into `.jump joinLbl (flattenArgs vs)`. -/
def spliceRet {V : Ty → Type} {L : List Ty → Type} {calleeRs callerRs : List Ty}
    (joinLbl : L calleeRs) : Expr (Arg V) L calleeRs → Expr V L callerRs
  | .let_ op k => .let_ (flattenOp op) fun xs => spliceRet joinLbl (k (toArgTup xs))
  | .roAddr sym k => .roAddr sym fun p => spliceRet joinLbl (k (.var p))
  | .fnAddr sym k => .fnAddr sym fun p => spliceRet joinLbl (k (.var p))
  | .load t a k => .load t (flattenArg a) fun v => spliceRet joinLbl (k (.var v))
  | .store v a k => .store (flattenArg v) (flattenArg a) (spliceRet joinLbl k)
  | .call f (hint := h) args k =>
      .call f (hint := h) (flattenArgs args) fun xs => spliceRet joinLbl (k (toArgTup xs))
  | .callTable tbl idx args k =>
      .callTable tbl (flattenArg idx) (flattenArgs args) fun xs =>
        spliceRet joinLbl (k (toArgTup xs))
  | .callInd fn args k =>
      .callInd (flattenArg fn) (flattenArgs args) fun xs =>
        spliceRet joinLbl (k (toArgTup xs))
  | .stackalloc size align body k =>
      .stackalloc size align
        (fun p d => spliceNoRet (body (.var p) d))
        (fun xs => spliceRet joinLbl (k (toArgTup xs)))
  | .jnz c t e => .jnz (flattenArg c) (spliceRet joinLbl t) (spliceRet joinLbl e)
  | .jump j args => .jump j (flattenArgs args)
  | .ret vs => .jump joinLbl (flattenArgs vs)
  | .exit f args => .exit f (flattenArgs args)
  | .hlt => .hlt
  | .group bodies k =>
      .group (fun Js => spliceRetB joinLbl (bodies Js)) (fun Js => spliceRet joinLbl (k Js))

/-- Block-list companion of `spliceRet`. -/
def spliceRetB {V : Ty → Type} {L : List Ty → Type} {calleeRs callerRs : List Ty}
    (joinLbl : L calleeRs) :
    {sig : List (List Ty)} → Blocks (Arg V) L calleeRs sig → Blocks V L callerRs sig
  | _, .nil => .nil
  | _, .cons b bs =>
      .cons (fun xs => spliceRet joinLbl (b (toArgTup xs))) (spliceRetB joinLbl bs)
end

/-! ## Callee lookup and PHOAS callsite inlining -/

/-- Look up an inlineable callee matching `(f, as, bs)` in `cands`, returning its typed body. -/
def lookupCallee : List Fn → Sym → (as bs : List Ty) → Option (Func as bs)
  | [], _, _, _ => none
  | fn :: rest, f, as, bs =>
      if fn.name == f && fn.stackBodiesNoRet then
        match listTyDecEq fn.as as, listTyDecEq fn.rs bs with
        | isTrue ha, isTrue hr => some (ha ▸ hr ▸ fn.body)
        | _, _ => lookupCallee rest f as bs
      else lookupCallee rest f as bs

mutual
/-- Inline calls to `cands` in `Expr V L rs`, splicing callee bodies via a 1-block join
`.group` around the call continuation. -/
def inlineExpr (cands : List Fn) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs
  | .let_ op k => .let_ op fun xs => inlineExpr cands (k xs)
  | .roAddr sym k => .roAddr sym fun p => inlineExpr cands (k p)
  | .fnAddr sym k => .fnAddr sym fun p => inlineExpr cands (k p)
  | .load t a k => .load t a fun v => inlineExpr cands (k v)
  | .store v a k => .store v a (inlineExpr cands k)
  | .call f (as := as) (bs := bs) (hint := h) args k =>
      if h == .noinline then
        .call f (hint := h) args fun xs => inlineExpr cands (k xs)
      else
        match lookupCallee cands f as bs with
        | some callee =>
            .group (sig := [bs])
              (fun _ => .cons (fun xs => inlineExpr cands (k xs)) .nil)
              (fun Js => spliceRet Js.1 (callee (Arg V) L args))
        | none =>
            .call f (hint := h) args fun xs => inlineExpr cands (k xs)
  | .callTable tbl idx args k =>
      .callTable tbl idx args fun xs => inlineExpr cands (k xs)
  | .callInd fn args k =>
      .callInd fn args fun xs => inlineExpr cands (k xs)
  | .stackalloc size align body k =>
      .stackalloc size align
        (fun p d => inlineExpr cands (body p d))
        (fun xs => inlineExpr cands (k xs))
  | .jnz c t e => .jnz c (inlineExpr cands t) (inlineExpr cands e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
      .group (fun Js => inlineBlocks cands (bodies Js)) (fun Js => inlineExpr cands (k Js))

/-- Block-list companion of `inlineExpr`. -/
def inlineBlocks (cands : List Fn) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => inlineExpr cands (b xs)) (inlineBlocks cands bs)
end

/-- Inline calls to `cands` inside a closed function `Func`. -/
def Func.inline (cands : List Fn) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  fun V L xs => inlineExpr cands (f V L xs)

/-- Inline calls to `cands` inside a named function `Fn`, keeping `name`, `as`, and `rs`. -/
def Fn.inline (cands : List Fn) (fn : Fn) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.inline cands fn.body⟩

/-! ## Module-level acyclic small-callee and policy-driven inliner -/

/-- Increment the static call-site count for `sym` in an association list. -/
def incCallSite : List (Sym × Nat) → Sym → List (Sym × Nat)
  | [], s => [(s, 1)]
  | (k, n) :: rest, s =>
      if k == s then (k, n + 1) :: rest else (k, n) :: incCallSite rest s

/-- Look up the static call-site count for `sym` (`0` if absent). -/
def lookupCallSite : List (Sym × Nat) → Sym → Nat
  | [], _ => 0
  | (k, n) :: rest, s => if k == s then n else lookupCallSite rest s

mutual
/-- Count static `.call` occurrences per callee symbol inside `Expr`. -/
def exprCallSites {rs : List Ty} (acc : List (Sym × Nat)) :
    Expr (fun _ => Unit) (fun _ => Unit) rs → List (Sym × Nat)
  | .let_ _ k => exprCallSites acc (k (Tup.units _))
  | .roAddr _ k => exprCallSites acc (k ())
  | .fnAddr _ k => exprCallSites acc (k ())
  | .load _ _ k => exprCallSites acc (k ())
  | .store _ _ k => exprCallSites acc k
  | .call f (bs := bs) _ k _ =>
      exprCallSites (incCallSite acc f) (k (Tup.units bs))
  | .callTable tbl (bs := bs) _ _ k =>
      exprCallSites (tbl.targets.foldl incCallSite acc) (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => exprCallSites acc (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      exprCallSites (exprCallSites acc (body () ())) (k (Tup.units ts))
  | .jnz _ t e => exprCallSites (exprCallSites acc t) e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => acc
  | .group (sig := sig) bodies k =>
      exprCallSites (blocksCallSites acc (bodies (Tup.units sig))) (k (Tup.units sig))

/-- Block-list companion of `exprCallSites`. -/
def blocksCallSites {rs : List Ty} (acc : List (Sym × Nat)) :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig →
    List (Sym × Nat)
  | _, .nil => acc
  | _, .cons b bs => blocksCallSites (exprCallSites acc (b (Tup.units _))) bs
end

/-- Count static `.call` occurrences for every callee across a function list. -/
def fnsCallSites (fns : List Fn) : List (Sym × Nat) :=
  fns.foldl
    (fun acc fn =>
      exprCallSites acc (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)))
    []

mutual
/-- Count `.call` nodes in `Expr`. -/
def exprNumCalls {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → Nat
  | .let_ _ k => exprNumCalls (k (Tup.units _))
  | .roAddr _ k => exprNumCalls (k ())
  | .fnAddr _ k => exprNumCalls (k ())
  | .load _ _ k => exprNumCalls (k ())
  | .store _ _ k => exprNumCalls k
  | .call _ (bs := bs) _ k _ => 1 + exprNumCalls (k (Tup.units bs))
  | .callTable _ (bs := bs) _ _ k => 1 + exprNumCalls (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => 1 + exprNumCalls (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      exprNumCalls (body () ()) + exprNumCalls (k (Tup.units ts))
  | .jnz _ t e => exprNumCalls t + exprNumCalls e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group (sig := sig) bodies k =>
      blocksNumCalls (bodies (Tup.units sig)) + exprNumCalls (k (Tup.units sig))

/-- Block-list companion of `exprNumCalls`. -/
def blocksNumCalls {rs : List Ty} :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => exprNumCalls (b (Tup.units _)) + blocksNumCalls bs
end

/-- True iff `fn` makes zero `.call`s (a leaf function). -/
def Fn.isLeaf (fn : Fn) : Bool :=
  exprNumCalls (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) == 0

/-- Total static `.call` count inside `fn`. -/
def Fn.numCalls (fn : Fn) : Nat :=
  exprNumCalls (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))

mutual
/-- True iff `Expr` contains a `.jump` targeting label ID `target`. -/
def exprJumpsTo (target : Nat) {rs : List Ty} (nl : Nat) :
    Expr (fun _ => Unit) (fun _ => Nat) rs → Bool
  | .let_ _ k => exprJumpsTo target nl (k (Tup.units _))
  | .roAddr _ k => exprJumpsTo target nl (k ())
  | .fnAddr _ k => exprJumpsTo target nl (k ())
  | .load _ _ k => exprJumpsTo target nl (k ())
  | .store _ _ k => exprJumpsTo target nl k
  | .call _ (bs := bs) _ k _ => exprJumpsTo target nl (k (Tup.units bs))
  | .callTable _ (bs := bs) _ _ k => exprJumpsTo target nl (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => exprJumpsTo target nl (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) _ k => exprJumpsTo target nl (k (Tup.units ts))
  | .jnz _ t e => exprJumpsTo target nl t || exprJumpsTo target nl e
  | .jump j _ => j == target
  | .ret _ | .exit _ _ | .hlt => false
  | .group (sig := sig) bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      blocksJumpsTo target nl' (bodies ls) || exprJumpsTo target nl' (k ls)

/-- Block-list companion of `exprJumpsTo`. -/
def blocksJumpsTo (target : Nat) {rs : List Ty} (nl : Nat) :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Nat) rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => exprJumpsTo target nl (b (Tup.units _)) || blocksJumpsTo target nl bs
end

mutual
/-- Count self-jumping single-block loop `.group`s in `Expr`. -/
def exprLoopsAux {rs : List Ty} (nl : Nat) : Expr (fun _ => Unit) (fun _ => Nat) rs → Nat
  | .let_ _ k => exprLoopsAux nl (k (Tup.units _))
  | .roAddr _ k => exprLoopsAux nl (k ())
  | .fnAddr _ k => exprLoopsAux nl (k ())
  | .load _ _ k => exprLoopsAux nl (k ())
  | .store _ _ k => exprLoopsAux nl k
  | .call _ (bs := bs) _ k _ => exprLoopsAux nl (k (Tup.units bs))
  | .callTable _ (bs := bs) _ _ k => exprLoopsAux nl (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k => exprLoopsAux nl (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      exprLoopsAux 1 (body () 0) + exprLoopsAux nl (k (Tup.units ts))
  | .jnz _ t e => exprLoopsAux nl t + exprLoopsAux nl e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group (sig := sig) bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      let bs := bodies ls
      let lp := match sig with
        | [_] => if blocksJumpsTo nl nl' bs then 1 else 0
        | _ => 0
      lp + blocksLoopsAux nl' bs + exprLoopsAux nl' (k ls)

/-- Block-list companion of `exprLoopsAux`. -/
def blocksLoopsAux {rs : List Ty} (nl : Nat) :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Nat) rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => exprLoopsAux nl (b (Tup.units _)) + blocksLoopsAux nl bs
end

/-- Number of self-jumping loop `.group`s inside `fn`. -/
def Fn.numLoops (fn : Fn) : Nat :=
  exprLoopsAux 0 (fn.body (fun _ => Unit) (fun _ => Nat) (Tup.units fn.as))

mutual
/-- Accumulate static `.call` sites occurring inside self-jumping loop `.group`s. -/
def exprLoopSitesAux {rs : List Ty} (nl : Nat) (inLoop : Bool) (acc : List (Sym × Nat)) :
    Expr (fun _ => Unit) (fun _ => Nat) rs → List (Sym × Nat)
  | .let_ _ k => exprLoopSitesAux nl inLoop acc (k (Tup.units _))
  | .roAddr _ k => exprLoopSitesAux nl inLoop acc (k ())
  | .fnAddr _ k => exprLoopSitesAux nl inLoop acc (k ())
  | .load _ _ k => exprLoopSitesAux nl inLoop acc (k ())
  | .store _ _ k => exprLoopSitesAux nl inLoop acc k
  | .call f (bs := bs) _ k _ =>
      let acc' := if inLoop then incCallSite acc f else acc
      exprLoopSitesAux nl inLoop acc' (k (Tup.units bs))
  | .callTable tbl (bs := bs) _ _ k =>
      let acc' := if inLoop then tbl.targets.foldl incCallSite acc else acc
      exprLoopSitesAux nl inLoop acc' (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k =>
      exprLoopSitesAux nl inLoop acc (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      let acc1 := exprLoopSitesAux 1 inLoop acc (body () 0)
      exprLoopSitesAux nl inLoop acc1 (k (Tup.units ts))
  | .jnz _ t e => exprLoopSitesAux nl inLoop (exprLoopSitesAux nl inLoop acc t) e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => acc
  | .group (sig := sig) bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      let bs := bodies ls
      let isLp := match sig with
        | [_] => blocksJumpsTo nl nl' bs
        | _ => false
      let acc1 := blocksLoopSitesAux nl' (inLoop || isLp) acc bs
      exprLoopSitesAux nl' inLoop acc1 (k ls)

/-- Block-list companion of `exprLoopSitesAux`. -/
def blocksLoopSitesAux {rs : List Ty} (nl : Nat) (inLoop : Bool) (acc : List (Sym × Nat)) :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Nat) rs sig → List (Sym × Nat)
  | _, .nil => acc
  | _, .cons b bs =>
      blocksLoopSitesAux nl inLoop (exprLoopSitesAux nl inLoop acc (b (Tup.units _))) bs
end

/-- Record the minimum transitive hop distance `d` from a loop-hot call site for `k`. -/
def setMinLoopDepth : List (Sym × Nat) → Sym → Nat → List (Sym × Nat)
  | [], k, d => [(k, d)]
  | (s, n) :: rest, k, d =>
      if s == k then (s, Nat.min n d) :: rest else (s, n) :: setMinLoopDepth rest k d

/-- Look up the minimum transitive hop distance from a loop (`none` if unreachable). -/
def lookupLoopDepth? : List (Sym × Nat) → Sym → Option Nat
  | [], _ => none
  | (s, n) :: rest, k => if s == k then some n else lookupLoopDepth? rest k

/-- Count static `.call` sites inside loops across `fns`, propagating loop-hotness
top-down across caller-before-callee `fns.reverse` up to `maxHops` callee hops. -/
def fnsLoopCallSitesBounded (maxHops : Nat) (fns : List Fn) : List (Sym × Nat) :=
  let step (st : List (Sym × Nat) × List (Sym × Nat)) (fn : Fn) :=
    let (acc, depths) := st
    let bodyLoop := fn.body (fun _ => Unit) (fun _ => Nat) (Tup.units fn.as)
    let direct := exprLoopSitesAux 0 false [] bodyLoop
    let acc1 := exprLoopSitesAux 0 false acc bodyLoop
    let depths1 := direct.foldl (fun dep (s, _) => setMinLoopDepth dep s 0) depths
    match lookupLoopDepth? depths fn.name with
    | some d =>
        if d < maxHops then
          let bodyCalls := fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)
          let callees := exprCallSites [] bodyCalls
          let acc2 := callees.foldl
            (fun a (s, _) => if lookupCallSite a s > 0 then a else incCallSite a s) acc1
          let depths2 := callees.foldl
            (fun dep (s, _) => setMinLoopDepth dep s (d + 1)) depths1
          (acc2, depths2)
        else (acc1, depths1)
    | none => (acc1, depths1)
  (fns.reverse.foldl step ([], [])).1

/-- Count static `.call` sites occurring inside loops across a function list,
propagating 1 transitive hop to direct callees of loop-hot functions. -/
def fnsLoopCallSites (fns : List Fn) : List (Sym × Nat) :=
  fnsLoopCallSitesBounded 1 fns

/-! ## Generic `W6-E` Size, Loop-Depth, and Register-Pressure Cost Model -/

/-- True iff `op` is a zero-cost register copy or width-truncation/zero-extension cast. -/
def isZeroCostInlOp : {sig rs : List Ty} → OpCode sig rs → Bool
  | _, _, .copy _ | _, _, .zext _ _ | _, _, .trunc _ _ => true
  | _, _, _ => false

/-- Insert `x` into a deduplicated `Nat` list. -/
def inlNatAdd (x : Nat) (xs : List Nat) : List Nat :=
  if xs.contains x then xs else x :: xs

/-- Left-to-right deduplicated union of two `Nat` lists. -/
def inlNatUnion (a b : List Nat) : List Nat :=
  b.foldl (fun acc x => inlNatAdd x acc) a

/-- Variable IDs (`Nat`) referenced in a single `Arg (fun _ => Nat) t`. -/
def inlArgVars {t : Ty} (a : Arg (fun _ => Nat) t) : List Nat :=
  match a with | .var i => [i] | .imm _ => []

/-- Variable IDs (`Nat`) referenced across a `Tup (Arg (fun _ => Nat)) ts`. -/
def inlTupVars : {ts : List Ty} → Tup (Arg (fun _ => Nat)) ts → List Nat
  | [], () => []
  | _ :: _, (a, as) => inlNatUnion (inlArgVars a) (inlTupVars as)

/-- Variable IDs (`Nat`) referenced by an `Op (fun _ => Nat) rs`. -/
def inlOpVars {rs : List Ty} (op : Op (fun _ => Nat) rs) : List Nat :=
  inlTupVars op.args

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
def isTrivInlCNode : InlCNode → Bool
  | .step _ _ _ k => isTrivInlCNode k
  | .jmp _ _ | .term _ _ => true
  | _ => false

/-- Number of blocks in an `InlCBlocks` list. -/
def inlCBlocksLen : InlCBlocks → Nat
  | .nil => 0
  | .cons _ _ bs => 1 + inlCBlocksLen bs

mutual
/-- Reify a PHOAS `Expr` once in `O(N)` into an `InlCNode`, coalescing `.copy`, `.zext`,
and `.trunc` single-variable bindings directly at PHOAS binder instantiation time. -/
def toInlCNode {rs : List Ty} (nv nl : Nat) :
    Expr (fun _ => Nat) (fun _ => Nat) rs → InlCNode
  | .let_ ⟨.copy _, (.var src, ())⟩ k => toInlCNode nv nl (k (src, ()))
  | .let_ ⟨.zext _ _, (.var src, ())⟩ k => toInlCNode nv nl (k (src, ()))
  | .let_ ⟨.trunc _ _, (.var src, ())⟩ k => toInlCNode nv nl (k (src, ()))
  | .let_ (ts := ts) op k =>
      let c := if isZeroCostInlOp op.code then 0 else 1
      .step c nv (inlOpVars op) (toInlCNode (nv + ts.length) nl (k (Tup.levels ts nv)))
  | .roAddr _ k =>
      .step 1 nv [] (toInlCNode (nv + 1) nl (k nv))
  | .fnAddr _ k =>
      .step 1 nv [] (toInlCNode (nv + 1) nl (k nv))
  | .load _ a k =>
      .step 1 nv (inlArgVars a) (toInlCNode (nv + 1) nl (k nv))
  | .store v a k =>
      .step 1 nv (inlNatUnion (inlArgVars v) (inlArgVars a)) (toInlCNode nv nl k)
  | .call f (bs := bs) args k _ =>
      .call f nv (inlTupVars args)
        (toInlCNode (nv + bs.length) nl (k (Tup.levels bs nv)))
  | .callTable _ (bs := bs) idx args k =>
      .step 1 nv (inlNatUnion (inlArgVars idx) (inlTupVars args))
        (toInlCNode (nv + bs.length) nl (k (Tup.levels bs nv)))
  | .callInd fn (bs := bs) args k =>
      .step 1 nv (inlNatUnion (inlArgVars fn) (inlTupVars args))
        (toInlCNode (nv + bs.length) nl (k (Tup.levels bs nv)))
  | .stackalloc _ _ (ts := ts) body k =>
      .stack nv (toInlCNode (nv + 1) 1 (body nv 0))
        (toInlCNode (nv + ts.length) nl (k (Tup.levels ts nv)))
  | .jnz c t e =>
      let ct := toInlCNode nv nl t
      let ce := toInlCNode nv nl e
      .jnz (inlArgVars c) (isTrivInlCNode ct) (isTrivInlCNode ce) ct ce
  | .jump j args => .jmp j (inlTupVars args)
  | .ret vs | .exit _ vs => .term 1 (inlTupVars vs)
  | .hlt => .term 1 []
  | .group (sig := sig) bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      .grp nv nl (toInlCBlocks nv nl nl' (bodies ls)) (toInlCNode nv nl' (k ls))

/-- Block-list companion of `toInlCNode`. -/
def toInlCBlocks {rs : List Ty} (nv curLbl nl' : Nat) :
    {sig : List (List Ty)} → Blocks (fun _ => Nat) (fun _ => Nat) rs sig → InlCBlocks
  | _, .nil => .nil
  | ts :: _, .cons b bs =>
      .cons curLbl (toInlCNode (nv + ts.length) nl' (b (Tup.levels ts nv)))
        (toInlCBlocks nv (curLbl + 1) nl' bs)
end

/-- Look up a `Nat`-keyed entry in an association list (`d` if absent). -/
def inlLookupNatMap {α : Type} (d : α) : List (Nat × α) → Nat → α
  | [], _ => d
  | (k, v) :: rest, q => if k == q then v else inlLookupNatMap d rest q

/-- Insert or overwrite a `Nat`-keyed entry in an association list. -/
def inlSetNatMap {α : Type} : List (Nat × α) → Nat → α → List (Nat × α)
  | [], k, v => [(k, v)]
  | (k0, v0) :: rest, k, v =>
      if k0 == k then (k, v) :: rest else (k0, v0) :: inlSetNatMap rest k v

mutual
/-- Single `O(N)` bottom-up sweep updating scoped label reachability and header liveness. -/
def sweepInlCNode (lblReach lblLive : List (Nat × List Nat)) :
    InlCNode → List Nat × List Nat × List (Nat × List Nat) × List (Nat × List Nat)
  | .step _ nv uses k =>
      let (rk, lk, lr, ll) := sweepInlCNode lblReach lblLive k
      (rk, inlNatUnion (lk.filter (· < nv)) uses, lr, ll)
  | .call _ nv uses k =>
      let (rk, lk, lr, ll) := sweepInlCNode lblReach lblLive k
      (rk, inlNatUnion (lk.filter (· < nv)) uses, lr, ll)
  | .jnz uses _ _ t e =>
      let (rt, lt, lr1, ll1) := sweepInlCNode lblReach lblLive t
      let (re, le, lr2, ll2) := sweepInlCNode lr1 ll1 e
      (inlNatUnion rt re, inlNatUnion uses (inlNatUnion lt le), lr2, ll2)
  | .jmp j uses =>
      let rj := inlNatAdd j (inlLookupNatMap [] lblReach j)
      let lj := inlNatUnion uses (inlLookupNatMap [] lblLive j)
      (rj, lj, lblReach, lblLive)
  | .term _ uses => ([], uses, lblReach, lblLive)
  | .stack nv body k =>
      let (_, lb, _, _) := sweepInlCNode [] [] body
      let (rk, lk, lr1, ll1) := sweepInlCNode lblReach lblLive k
      (rk, inlNatUnion (lb.filter (· < nv)) (lk.filter (· < nv)), lr1, ll1)
  | .grp nv nl blocks k =>
      let nl' := nl + inlCBlocksLen blocks
      let (rk, lk, lr0, ll0) := sweepInlCNode lblReach lblLive k
      let (rBs, lBs, lr1, ll1) := sweepInlCBlocks nv nl' lr0 ll0 blocks
      ((inlNatUnion rk rBs).filter (· < nl), inlNatUnion lk lBs, lr1, ll1)

/-- Block-list companion of `sweepInlCNode`. -/
def sweepInlCBlocks (nv nl' : Nat) (lr ll : List (Nat × List Nat)) :
    InlCBlocks → List Nat × List Nat × List (Nat × List Nat) × List (Nat × List Nat)
  | .nil => ([], [], lr, ll)
  | .cons lbl b bs =>
      let (rb, lb, lr1, ll1) := sweepInlCNode lr ll b
      let rbScoped := rb.filter (· < nl')
      let lbOuter := lb.filter (· < nv)
      let lr2 := inlSetNatMap lr1 lbl rbScoped
      let ll2 := inlSetNatMap ll1 lbl lbOuter
      let (rRest, lRest, lr3, ll3) := sweepInlCBlocks nv nl' lr2 ll2 bs
      (inlNatUnion rbScoped rRest, inlNatUnion lbOuter lRest, lr3, ll3)
end

/-- Aggregated static call-edge summary for `(caller, callee)` inside one caller function. -/
structure InlCallEdge where
  callee : Sym
  count : Nat
  maxDepth : Nat
  maxLive : Nat
  allTriv : Bool
  deriving DecidableEq, Repr

/-- Record one call-site observation `(f, d, lv, triv)` into an `InlCallEdge` list. -/
def addInlCallEdge (f : Sym) (d lv : Nat) (triv : Bool) :
    List InlCallEdge → List InlCallEdge
  | [] => [⟨f, 1, d, lv, triv⟩]
  | e :: rest =>
      if e.callee == f then
        ⟨f, e.count + 1, Nat.max e.maxDepth d, Nat.max e.maxLive lv,
         e.allTriv && triv⟩ :: rest
      else e :: addInlCallEdge f d lv triv rest

/-- Merge two `InlCallEdge` summaries across sibling control-flow subtrees. -/
def mergeInlCallEdges (a b : List InlCallEdge) : List InlCallEdge :=
  b.foldl (fun acc x =>
    match acc.find? (fun y => y.callee == x.callee) with
    | none => acc ++ [x]
    | some _ => acc.map fun y =>
        if y.callee == x.callee then
          ⟨y.callee, y.count + x.count, Nat.max y.maxDepth x.maxDepth,
           Nat.max y.maxLive x.maxLive, y.allTriv && x.allTriv⟩
        else y) a

mutual
/-- Collect effective post-simplification instruction count, peak live GPR pressure, total
`.call` count, and per-callee `InlCallEdge` summaries in `O(N)`. -/
def collectInlCNode (loopLbls : List Nat) (lblReach lblLive : List (Nat × List Nat))
    (enclLoops : List Nat) (inTriv : Bool) :
    InlCNode → List Nat × List Nat × Nat × Nat × Nat × List InlCallEdge
  | .step cost nv uses k =>
      let (rk, lk, szK, pkK, nCalls, csK) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops inTriv k
      let lkPre := lk.filter (· < nv)
      let lv0 := inlNatUnion lkPre uses
      (rk, lv0, cost + szK, Nat.max pkK (Nat.max lv0.length lk.length), nCalls, csK)
  | .call f nv uses k =>
      let (rk, lk, szK, pkK, nCalls, csK) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops inTriv k
      let lkPre := lk.filter (· < nv)
      let lv0 := inlNatUnion lkPre uses
      let activeLoops := enclLoops.filter (fun lp => rk.contains lp)
      let cs' := addInlCallEdge f activeLoops.length lkPre.length inTriv csK
      (rk, lv0, 2 + szK, Nat.max pkK (Nat.max lv0.length lk.length), nCalls + 1, cs')
  | .jnz uses tTriv eTriv t e =>
      let (rt, lt, szT, pkT, ncT, csT) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops (inTriv || eTriv) t
      let (re, le, szE, pkE, ncE, csE) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops (inTriv || tTriv) e
      let lv0 := inlNatUnion uses (inlNatUnion lt le)
      (inlNatUnion rt re, lv0, 1 + szT + szE,
       Nat.max (Nat.max pkT pkE) lv0.length, ncT + ncE, mergeInlCallEdges csT csE)
  | .jmp j uses =>
      let rj := inlNatAdd j (inlLookupNatMap [] lblReach j)
      let lj := inlNatUnion uses (inlLookupNatMap [] lblLive j)
      let jmpCost := if loopLbls.contains j then 1 else 0
      (rj, lj, jmpCost, lj.length, 0, [])
  | .term cost uses => ([], uses, cost, uses.length, 0, [])
  | .stack nv body k =>
      let (_, _, lr1, ll1) := sweepInlCNode [] [] body
      let (_, _, lr2, ll2) := sweepInlCNode lr1 ll1 body
      let bodyLoops :=
        lr2.foldl (fun acc (lbl, r) => if r.contains lbl then lbl :: acc else acc) []
      let (_, lb, szB, pkB, ncB, csB) := collectInlCNode bodyLoops lr2 ll2 [] false body
      let (rk, lk, szK, pkK, ncK, csK) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops inTriv k
      let lv0 := inlNatUnion (lb.filter (· < nv)) (lk.filter (· < nv))
      (rk, lv0, 1 + szB + szK, Nat.max (Nat.max pkB pkK) lv0.length,
       ncB + ncK, mergeInlCallEdges csB csK)
  | .grp nv nl blocks k =>
      let (rk, lk, szK, pkK, ncK, csK) :=
        collectInlCNode loopLbls lblReach lblLive enclLoops inTriv k
      let (rBs, lBs, szBs, pkBs, ncBs, csBs) :=
        collectInlCBlocks nv loopLbls lblReach lblLive enclLoops inTriv blocks
      let lv0 := inlNatUnion lk lBs
      ((inlNatUnion rk rBs).filter (· < nl), lv0, szK + szBs,
       Nat.max (Nat.max pkK pkBs) lv0.length, ncK + ncBs, mergeInlCallEdges csBs csK)

/-- Block-list companion of `collectInlCNode`. -/
def collectInlCBlocks (nv : Nat) (loopLbls : List Nat)
    (lblReach lblLive : List (Nat × List Nat)) (enclLoops : List Nat) (inTriv : Bool) :
    InlCBlocks → List Nat × List Nat × Nat × Nat × Nat × List InlCallEdge
  | .nil => ([], [], 0, 0, 0, [])
  | .cons lbl b bs =>
      let isLp := loopLbls.contains lbl
      let encl' := if isLp then lbl :: enclLoops else enclLoops
      let triv' := if isLp then false else inTriv
      let (rb, lb, szB, pkB, ncB, csB) :=
        collectInlCNode loopLbls lblReach lblLive encl' triv' b
      let lbOuter := lb.filter (· < nv)
      let (rRest, lRest, szRest, pkRest, ncRest, csRest) :=
        collectInlCBlocks nv loopLbls lblReach lblLive enclLoops inTriv bs
      (inlNatUnion rb rRest, inlNatUnion lbOuter lRest,
       (if isLp then 1 else 0) + szB + szRest, Nat.max pkB pkRest, ncB + ncRest,
       mergeInlCallEdges csB csRest)
end

/-- Structural cost-model summary of a function `Fn`. -/
structure FnCostSummary where
  name : Sym
  effSize : Nat
  numLoops : Nat
  numCalls : Nat
  peakLive : Nat
  edges : List InlCallEdge
  deriving DecidableEq, Repr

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
  deriving DecidableEq, Repr, Inhabited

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
def insertSummaryByEff (p : FnCostSummary) : List FnCostSummary → List FnCostSummary
  | [] => [p]
  | q :: qs => if p.effSize ≤ q.effSize then p :: q :: qs else q :: insertSummaryByEff p qs

/-- Sort `FnCostSummary` entries ascending by `effSize`. -/
def sortSummariesByEff : List FnCostSummary → List FnCostSummary
  | [] => []
  | p :: ps => insertSummaryByEff p (sortSummariesByEff ps)

/-- Select eligible callee names for `fn` under `cm : InlineCostModel` and `siteCounts`. -/
def selectCandsGenericNames (cm : InlineCostModel) (keepOutOfLine : List String)
    (siteCounts : List (Sym × Nat)) (cands : List Fn) (fn : Fn) : List Sym :=
  let caller := fn.costSummary
  let baseCap :=
    if caller.effSize + 180 > cm.maxCallerCap then caller.effSize + 180 else cm.maxCallerCap
  let elig := caller.edges.filterMap fun edge =>
    if keepOutOfLine.contains edge.callee then none
    else
      match cands.find? (fun c => c.name == edge.callee) with
      | none => none
      | some cFn =>
          let cal := cFn.costSummary
          let sites := lookupCallSite siteCounts cal.name
          if cm.allowEdge sites caller edge cal then some cal else none
  let sorted := sortSummariesByEff elig
  let (_, chosen) := sorted.foldl (fun (curSz, acc) cal =>
    let k := match caller.edges.find? (fun e => e.callee == cal.name) with
      | some e => e.count | none => 1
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
    (match policy.maxCalleeLoops with | none => true | some cap => fn.numLoops ≤ cap) &&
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
  match lookupFnInlineAttr policy.fnAttrs fn.name with
  | .noinline | .cold => false
  | .alwaysInline | .inline => !policy.keepOutOfLine.contains fn.name
  | .auto =>
      match policy.costModel? with
      | some cm =>
          !policy.keepOutOfLine.contains fn.name &&
          Nat.ble fn.effSize cm.maxCandEffSize
      | none =>
          let sz := fn.size
          !policy.keepOutOfLine.contains fn.name &&
          policy.structuralOk sites loopSites sz fn &&
          Nat.ble sz (policy.effectiveBudget sites fn.isLeaf fn.name)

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
    (budget : Sym → Nat) : List Fn → List (Fn × Nat)
  | [] => []
  | c :: cs =>
      let rest := filterRelevantCands callerCalls allowElevated budget cs
      if lookupCallSite callerCalls c.name == 0 then rest
      else
        let sz := c.size
        if allowElevated || sz ≤ budget c.name then (c, sz) :: rest else rest

/-- Insert `(fn, sz)` into a list sorted ascending by cached size `sz`. -/
def insertPairBySize (p : Fn × Nat) : List (Fn × Nat) → List (Fn × Nat)
  | [] => [p]
  | q :: qs => if p.2 ≤ q.2 then p :: q :: qs else q :: insertPairBySize p qs

/-- Sort `(fn, sz)` pairs ascending by cached `sz` so smallest callees fit first. -/
def sortPairsBySize : List (Fn × Nat) → List (Fn × Nat)
  | [] => []
  | p :: ps => insertPairBySize p (sortPairsBySize ps)

/-- Greedily filter cached `(callee, sz)` pairs so `curSz + ∑ (k * sz) ≤ maxSz`. -/
def selectCandsAux (callerCalls : List (Sym × Nat)) (maxSz : Nat) :
    Nat → List (Fn × Nat) → List Fn
  | _, [] => []
  | curSz, (c, csz) :: cs =>
      let k := lookupCallSite callerCalls c.name
      let add := k * csz
      if curSz + add ≤ maxSz then
        c :: selectCandsAux callerCalls maxSz (curSz + add) cs
      else
        selectCandsAux callerCalls maxSz curSz cs

/-- True if a branch arm contains only pure `let_` bindings before `.jump` or `.ret`. -/
def isTrivialArm {L : List Ty → Type} {rs : List Ty} :
    Expr (fun _ => Unit) L rs → Bool
  | .let_ _ k => isTrivialArm (k (Tup.units _))
  | .jump _ _ | .ret _ => true
  | _ => false

mutual
/-- Collect `(callee, inTrivialSiblingGuard)` pairs across all call sites of an `Expr`. -/
def exprTrivGuardCalls {rs : List Ty} (nl : Nat) (inTriv : Bool) :
    Expr (fun _ => Unit) (fun _ => Nat) rs → List (Sym × Bool)
  | .let_ _ k => exprTrivGuardCalls nl inTriv (k (Tup.units _))
  | .roAddr _ k => exprTrivGuardCalls nl inTriv (k ())
  | .fnAddr _ k => exprTrivGuardCalls nl inTriv (k ())
  | .load _ _ k => exprTrivGuardCalls nl inTriv (k ())
  | .store _ _ k => exprTrivGuardCalls nl inTriv k
  | .call f (bs := bs) _ k _ =>
      (f, inTriv) :: exprTrivGuardCalls nl inTriv (k (Tup.units bs))
  | .callTable tbl (bs := bs) _ _ k =>
      tbl.targets.map (fun f => (f, inTriv)) ++ exprTrivGuardCalls nl inTriv (k (Tup.units bs))
  | .callInd _ (bs := bs) _ k =>
      exprTrivGuardCalls nl inTriv (k (Tup.units bs))
  | .stackalloc _ _ (ts := ts) body k =>
      exprTrivGuardCalls 1 inTriv (body () 0) ++
        exprTrivGuardCalls nl inTriv (k (Tup.units ts))
  | .jnz _ t e =>
      exprTrivGuardCalls nl (inTriv || isTrivialArm e) t ++
        exprTrivGuardCalls nl (inTriv || isTrivialArm t) e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => []
  | .group (sig := sig) bodies k =>
      let ls := Tup.levels sig nl
      let nl' := nl + sig.length
      blocksTrivGuardCalls nl' inTriv (bodies ls) ++
        exprTrivGuardCalls nl' inTriv (k ls)

/-- Collect `(callee, inTrivialSiblingGuard)` pairs across all blocks of a `Blocks`. -/
def blocksTrivGuardCalls {rs : List Ty} (nl : Nat) (inTriv : Bool) :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Nat) rs sig →
    List (Sym × Bool)
  | _, .nil => []
  | _, .cons b bs =>
      exprTrivGuardCalls nl inTriv (b (Tup.units _)) ++
        blocksTrivGuardCalls nl inTriv bs
end

/-- Compute `(effAllow, effBudget, initCallerSz, maxCallerSz)` for caller `fn`, supporting both
legacy `InlinePolicy` gates and `policy.costModel?` (`InlineCostModel`). -/
def callerEffectiveGates (policy : InlinePolicy) (siteCounts : List (Sym × Nat))
    (callerCalls : List (Sym × Nat)) (cands : List Fn) (fn : Fn) :
    Bool × (Sym → Nat) × Nat × Nat :=
  match policy.costModel? with
  | some cm =>
      let chosen := selectCandsGenericNames cm policy.keepOutOfLine siteCounts cands fn
      let b : Sym → Nat := fun s =>
        if chosen.contains s then
          match cands.find? (fun c => c.name == s) with
          | some c => c.size
          | none => 0
        else 0
      let totRaw := cands.foldl
        (fun acc c =>
          if chosen.contains c.name then acc + lookupCallSite callerCalls c.name * c.size
          else acc)
        1
      (false, b, 0, totRaw)
  | none =>
      let callerNCalls := callerCalls.foldl (fun a p => a + p.2) 0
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
            match cands.find? (fun c => c.name == s) with
            | none => policy.budget s
            | some c =>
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
      (effAllow, effBudget, fn.size, policy.maxCallerSize)

/-- Filter `cands` for caller `fn` using `policy`, module-wide `siteCounts`, and the 3-level
precedence lattice (call-site `InlineHint` > callee `FnInlineAttr` > `policy` heuristic). -/
def selectCandsForCallerWithSites (policy : InlinePolicy) (siteCounts : List (Sym × Nat))
    (cands : List Fn) (fn : Fn) : List Fn :=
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
         inlineCandidateBaseOkPolicy policy (lookupCallSite siteCounts c.name) 0 c))
    let callerCalls :=
      exprCallSites [] (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))
    let g := callerEffectiveGates policy siteCounts callerCalls remCands fn
    let boostHintBudget : Sym → Nat := fun s =>
      let hasPosSite := activeHints.any fun (nm, h) => nm == s && h == .inline
      let hasPosAttr :=
        !policy.keepOutOfLine.contains s &&
        lookupFnInlineAttr policy.fnAttrs s == .inline
      if hasPosSite || hasPosAttr then
        match remCands.find? (fun c => c.name == s) with
        | some c => Nat.max (g.2.1 s) c.size
        | none => g.2.1 s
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
    (extSigs : List SigEntry) (exits : List Sym) :
    List SigEntry → List Fn → List Fn → List Fn
  | _, _, [] => []
  | seenSigs, cands, fn :: rest =>
      let candsFn := selectCandsForCallerWithSites policy siteCounts cands fn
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
