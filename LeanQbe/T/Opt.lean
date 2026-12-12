module

public import LeanQbe.T.Flat
public import LeanQbe.T.OptUtil
public import LeanQbe.T.Fold
public import LeanQbe.T.Canon
public import LeanQbe.T.Copy
public import LeanQbe.T.Gvn
public import LeanQbe.T.DceParam
public import LeanQbe.T.DivConst
public import LeanQbe.T.MemLoad
public import LeanQbe.T.OptFlatLoadGatherCore
public import LeanQbe.T.Peel
public import LeanQbe.T.IfOpt
public import LeanQbe.T.SimplifyGroupPlan
public import LeanQbe.T.Licm
public import LeanQbe.T.AddrRangeOpt
public import LeanQbe.T.LoopRotate
public import LeanQbe.T.CondThreadOpt
public import LeanQbe.T.TailDup
public import LeanQbe.T.ZeroPeel
public import LeanQbe.T.CopyWiden
public import LeanQbe.T.AssumeBits
public import LeanQbe.T.Inline
public import LeanQbe.T.Module

/-!
# The Staged Typed-IR Mid-End Pipeline

* `Func.opt`: legacy mid-end (`fold → copy → gvn → copy → fold → dceP`).
* `Func.earlyOpt`: pre-`Legal` pipeline (`fold → canon → copy → gvn → copy → fold → ifOpt →
  simplifyGroupFast → peelFast 24 → zeroPeelWith { peelBudget := 24 } → copy → fold → dceP →
  renorm`), simplifying source and inlined bodies, if-converting branch diamonds, widening
  constant-fill loops, and peeling bounded loops while preserving multi-word widening
  arithmetic (`addc`/`subb`/`mulx` chains).
* `Func.lateOpt`: post-`Legal` pipeline (`fold → canon → divConst → copy → renorm → memLoad →
  gvn → assumeBits → fold → renorm → ifOptBits → simplifyGroupFast → assumeElim →
  deadLoadElim → fold → addrRangeOpt → gvn → renorm → licm → dceP → loopRotate → renorm →
  condThreadLateOpt → fold → dceP → tailDup → mergeRets → renorm`), running target-safe scalar
  division reduction, memory load forwarding, known-bits simplification, machine-width
  if-conversion, loop-aware address reassociation and range-check collapse, loop-invariant code
  motion, CFG loop rotation, conditional branch threading, tail duplication, epilogue merging, and
  cleanup before `Rega`.
* `Fn.renorm` / `Module.optInline`: acyclic small-callee inlining followed by materialized
  AST renormalization.

Correctness (`LeanQbe/T/OptLemmas.lean`): `Func.opt_wf`, `Func.opt_spec`, `Func.earlyOpt_wf`,
`Func.earlyOpt_spec`, `Func.lateOpt_wf`, `Func.lateOpt_spec`, `Module.optInline_ok`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-- Run the legacy mid-end optimization pipeline on a closed typed function. -/
def Func.opt {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.dceP (Func.fold (Func.copy (Func.gvn (Func.copy (Func.fold f)))))

mutual
/-- Count jumps targeting de Bruijn label index `d` inside a `TFlat` AST. -/
def tflatJumps {rs : List Ty} (d : Nat) : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k | .stackalloc _ _ _ _ k => tflatJumps d k
  | .jnz _ t e => tflatJumps d t + tflatJumps d e
  | .jump j _ => if j == d then 1 else 0
  | .ret _ | .exit _ _ | .hlt => 0
  | .group (sig := sig) bodies k =>
    tblocksJumps (d + sig.length) bodies + tflatJumps (d + sig.length) k

/-- Block-list companion of `tflatJumps`. -/
def tblocksJumps {rs : List Ty} (d : Nat) : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => tflatJumps d b + tblocksJumps d bs
end

mutual
/-- Node count of a `TFlat` AST (linear `O(N)` proxy for `exprSizeJ`). -/
def tflatSize {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => 1 + tflatSize k
  | .stackalloc _ _ _ body k => 1 + tflatSize body + tflatSize k
  | .jnz _ t e => 1 + tflatSize t + tflatSize e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 1
  | .group bodies k => 1 + tblocksSize bodies + tflatSize k

/-- Block-list companion of `tflatSize`. -/
def tblocksSize {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => tflatSize b + tblocksSize bs
end

mutual
/-- Count self-jumping single-block loops inside a `TFlat` AST. -/
def tflatLoops {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => tflatLoops k
  | .stackalloc _ _ _ body k => tflatLoops body + tflatLoops k
  | .jnz _ t e => tflatLoops t + tflatLoops e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group (sig := [_]) (.cons b .nil) k =>
    (if tflatJumps 0 b > 0 then 1 else 0) + tflatLoops b + tflatLoops k
  | .group (sig := _) bodies k => tblocksLoops bodies + tflatLoops k

/-- Block-list companion of `tflatLoops`. -/
def tblocksLoops {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => tflatLoops b + tblocksLoops bs
end

/-! ## Optimization Configuration & Structural Gate Predicates -/

/-- Pass-gating and profitability configuration for staged mid-end pipelines (`Func.earlyOptWith`,
`Func.lateOptWithCfg`, `Main.compile*WithCfg`, `MainFlat`, and CLI `--opt-flags`).
Defaults (`{}`) select `-O2` with `dcePRounds := 0` (preserving precomputed oracle parity) and
flat-leaf loop/group pass skipping; `OptConfig.o3` (`-O3`) or `--opt-flags=dce-rounds=2` enables
multi-round `dcePWithFlat` fixpoint iteration. -/
structure OptConfig where
  /-- Enable pre-`Legal` optimization (`Func.earlyOptWith`). `false` matches `-O0`. -/
  enableEarly : Bool := true
  /-- Enable post-`Legal` optimization (`Func.lateOptWithCfg` / `midStage`). `false` matches
  `-O0` (`Legal` + `Rega` only). -/
  enableLate : Bool := true
  /-- Skip loop/group-only passes (`ifOpt`, `zeroPeel`, `tailDup`, `licm`, `licmPure`,
  `loopRotate`, extra `dceP` rounds) when `!hasAnyGroup` or `tflatLoops == 0`. -/
  skipLeafLoopPasses : Bool := true
  /-- Enable diamond if-conversion (`ifOpt` / `ifOptBits`). -/
  ifOpt : Bool := true
  /-- Enable join-group simplification (`simplifyGroupFast`). -/
  simplifyGroup : Bool := true
  /-- Enable bounded 1-iteration loop peeling (`peelFastWith`). -/
  peel : Bool := true
  /-- Maximum `tflatSize` eligible for `peelFastWith`. -/
  peelMaxSize : Nat := 40
  /-- Peeling budget passed to `Func.peel`. -/
  peelBudget : Nat := 24
  /-- Enable constant-fill widening and 1st-iteration peeling (`zeroPeelWith`). -/
  zeroPeel : Bool := true
  /-- Peeling budget passed to `Func.zeroPeelWith`. -/
  zeroPeelBudget : Nat := 24
  /-- Number of extra `dceP` fixpoint rounds (`dcePWith true false dcePRounds`, default `0`;
  set `≥ 1` via `OptConfig.o3` or `--opt-flags=dce-rounds=2` for join-to-join dead-param chains). -/
  dcePRounds : Nat := 0
  /-- Enable dead-binding and dead-group-parameter elimination (`dceP`). -/
  dceP : Bool := true
  /-- Enable constant division strength reduction (`divConst`). -/
  divConst : Bool := true
  /-- Enable store-to-load / dominating load forwarding (`memLoad`). -/
  memLoad : Bool := true
  /-- Enable little-endian multi-byte load-gather coalescing (`loadGather`). -/
  loadGather : Bool := true
  /-- Enable `.bits` assumption bit-propagation (`assumeBits`). -/
  assumeBits : Bool := true
  /-- Enable unreachable assumption elimination (`assumeElim`). -/
  assumeElim : Bool := true
  /-- Enable dead-load elimination (`deadLoadElim`). -/
  deadLoadElim : Bool := true
  /-- Enable multi-IV counted copy-loop widening (`copyWidenWith`). -/
  copyWiden : Bool := true
  /-- Enable loop address reassociation and range-check collapse (`addrRangeOpt`). -/
  addrRange : Bool := true
  /-- Enable global value numbering (`gvn`). -/
  gvn : Bool := true
  /-- Enable loop-invariant code motion and read-only load hoisting (`licm` / `licmPure`). -/
  licm : Bool := true
  /-- Enable CFG loop rotation (`loopRotate`). -/
  loopRotate : Bool := true
  /-- Minimum `tflatSize` threshold for `lateTailClean` when `tflatLoops == 0`. -/
  lateTailMinSize : Nat := 32
  /-- Enable dominating path-condition optimization (`pathCondOpt`). -/
  pathCond : Bool := true
  /-- Minimum `tflatSize` threshold for `pathCondOpt` inside `lateTailClean`. -/
  pathCondMinSize : Nat := 400
  /-- Enable branch conditional threading (`condThreadLateOpt`). -/
  condThread : Bool := true
  /-- Enable small-block tail duplication (`tailDup`). -/
  tailDup : Bool := true
  /-- Enable duplicate-epilogue merging (`mergeRets`). -/
  mergeRets : Bool := true
  deriving DecidableEq, Repr, Inhabited

namespace OptConfig

/-- `-O0` configuration: disables pre- and post-`Legal` optimization passes (`Legal` + `Rega`
only). -/
def o0 : OptConfig :=
  { enableEarly := false
  , enableLate := false
  , dcePRounds := 0 }

/-- `-O1` configuration: fast cleanup passes without heavy peeling, rotation, path-condition, or
tail-duplication passes. -/
def o1 : OptConfig :=
  { peel := false
  , zeroPeel := false
  , copyWiden := false
  , loopRotate := false
  , pathCond := false
  , tailDup := false
  , dcePRounds := 1 }

/-- Default `-O2` configuration (`{}`). -/
def o2 : OptConfig := {}

/-- `-O3` configuration: `-O2` plus multi-round `dcePWithFlat` (`dcePRounds := 2`) for
join-to-join dead-parameter chains. -/
def o3 : OptConfig := { dcePRounds := 2 }

/-- DOIT Constant-Time safe `OptConfig` preset: disables loop hoisting (`licm := false`),
loop peeling/rotation, load/assumption erasure (`memLoad`, `loadGather`, `assumeBits`,
`assumeElim`, `deadLoadElim`, `copyWiden`, `addrRange`), and branch/epilogue rewriting
(`pathCond`, `condThread`, `tailDup`, `mergeRets`). -/
def ctSafe : OptConfig :=
  { peel := false
  , zeroPeel := false
  , memLoad := false
  , loadGather := false
  , assumeBits := false
  , assumeElim := false
  , deadLoadElim := false
  , copyWiden := false
  , addrRange := false
  , licm := false
  , loopRotate := false
  , pathCond := false
  , condThread := false
  , tailDup := false
  , mergeRets := false }

end OptConfig

/-- True iff `tf` contains any `.group` node (`false` on loop-free flat leaf functions). -/
def hasAnyGroup {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => hasAnyGroup k
  | .stackalloc _ _ _ body k => hasAnyGroup body || hasAnyGroup k
  | .jnz _ t e => hasAnyGroup t || hasAnyGroup e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => false
  | .group .. => true

mutual
/-- True iff `tf` contains an eliminable `.group` candidate (an empty `.nil` group, an
acyclic single-block join group with `0` uses, tail-jump continuation, or single-use splice, or
a nested candidate inside a multi-block group). -/
def hasSimpGroup {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => hasSimpGroup k
  | .stackalloc _ _ _ body k => hasSimpGroup body || hasSimpGroup k
  | .jnz _ t e => hasSimpGroup t || hasSimpGroup e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => false
  | .group (sig := []) .nil _ => true
  | .group (sig := [_]) (.cons b .nil) k =>
    let tailJump := match k with | .jump 0 _ => true | _ => false
    let acyc := tflatJumps 0 b == 0
    let jc := tflatJumps 0 k
    (acyc && (jc == 0 || tailJump || jc == 1)) ||
      hasSimpGroup b || hasSimpGroup k
  | .group (sig := _) bodies k => hasSimpGroupB bodies || hasSimpGroup k

/-- Block-list companion of `hasSimpGroup`. -/
def hasSimpGroupB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => hasSimpGroup b || hasSimpGroupB bs
end

/-- Run `SgpImpl.simplifyGroupPlanFlat` when a join candidate is present, otherwise renormalize
via `denoteFunc`. -/
def Func.simplifyGroupFast {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  if hasSimpGroup tf then
    denoteFunc (SgpImpl.simplifyGroupPlanFlat as tf)
  else denoteFunc tf

/-- Renormalize and apply bounded loop peeling (`Func.peel`) only to compact single-loop
functions (`1` loop and `≤ maxSize` AST nodes), skipping `0`-loop flat leaf functions and
multi-loop functions. -/
def Func.peelFastWith (budget maxSize : Nat) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  if 0 < tflatLoops tf && tflatLoops tf ≤ 1 && tflatSize tf ≤ maxSize then
    denoteFunc (Peel.peelFlat as tf budget)
  else denoteFunc tf

/-- Renormalize and apply bounded loop peeling (`Func.peel`) to compact single-loop functions
(`1` loop and `≤ 40` AST nodes). -/
def Func.peelFast {as rs : List Ty} (f : Func as rs) (budget : Nat := 24) : Func as rs :=
  Func.peelFastWith budget 40 f

mutual
/-- Count `.ret` sites inside a `TFlat` AST. -/
def tflatRets {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k | .stackalloc _ _ _ _ k => tflatRets k
  | .jnz _ t e => tflatRets t + tflatRets e
  | .jump _ _ | .exit _ _ | .hlt => 0
  | .ret _ => 1
  | .group bodies k => tblocksRets bodies + tflatRets k

/-- Block-list companion of `tflatRets`. -/
def tblocksRets {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => tflatRets b + tblocksRets bs
end

/-- Decidable boolean equality on `Tup Val ts`. -/
def tupValBeq : {ts : List Ty} → Tup Val ts → Tup Val ts → Bool
  | [], (), () => true
  | t :: _, (a, as), (b, bs) =>
    (match Val.decEq t a b with | isTrue _ => true | isFalse _ => false) && tupValBeq as bs

/-- Extract all-immediate tuple values `Tup Val ts` from `Tup (Arg V) ts`, returning `none` if
any element is a `.var`. -/
def tupImm? {V : Ty → Type} : {ts : List Ty} → Tup (Arg V) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (.imm c, rest) => (tupImm? rest).map fun r => (c, r)
  | _ :: _, (.var _, _) => none

/-- Convert `Tup Val ts` into an all-immediate `Tup (Arg V) ts`. -/
def tupOfImm {V : Ty → Type} : {ts : List Ty} → Tup Val ts → Tup (Arg V) ts
  | [], () => ()
  | _ :: _, (c, cs) => (.imm c, tupOfImm cs)

/-- Increment count of constant return tuple `c` in `acc`, preserving first-seen order. -/
def addRetConst {rs : List Ty} (c : Tup Val rs) :
    List (Tup Val rs × Nat) → List (Tup Val rs × Nat)
  | [] => [(c, 1)]
  | (c', n) :: rest =>
    if tupValBeq c' c then (c', n + 1) :: rest
    else (c', n) :: addRetConst c rest

mutual
/-- Collect occurrence counts of all-immediate `.ret` tuples inside a `TFlat` AST. -/
def collectRetConsts {rs : List Ty} :
    TFlat rs → List (Tup Val rs × Nat) → List (Tup Val rs × Nat)
  | .let_ _ k, acc | .roAddr _ k, acc | .fnAddr _ k, acc | .load _ _ k, acc | .store _ _ k, acc
  | .call _ _ _ k _, acc | .callTable _ _ _ _ k, acc | .callInd _ _ _ k, acc
  | .stackalloc _ _ _ _ k, acc =>
    collectRetConsts k acc
  | .jnz _ t e, acc => collectRetConsts e (collectRetConsts t acc)
  | .jump _ _, acc | .exit _ _, acc | .hlt, acc => acc
  | .ret vs, acc =>
    match tupImm? vs with
    | some c => addRetConst c acc
    | none => acc
  | .group bodies k, acc => collectRetConsts k (collectRetConstsB bodies acc)

/-- Block-list companion of `collectRetConsts`. -/
def collectRetConstsB {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List (Tup Val rs × Nat) → List (Tup Val rs × Nat)
  | _, .nil, acc => acc
  | _, .cons b bs, acc => collectRetConstsB bs (collectRetConsts b acc)
end

/-- All-immediate return tuples occurring at `≥ 2` `.ret` sites (empty for void `rs = []`). -/
def sharedRetConsts {rs : List Ty} (tf : TFlat rs) : List (Tup Val rs) :=
  if rs.isEmpty then []
  else (collectRetConsts tf []).filterMap fun (c, n) => if n ≥ 2 then some c else none

/-- Block-parameter signature list for zero-parameter constant-return trampolines. -/
def constRetSig {rs : List Ty} (consts : List (Tup Val rs)) : List (List Ty) :=
  consts.map fun _ => []

/-- Fresh block-parameter de Bruijn variable indices for `ret (toArgTup r_params)`. -/
def retIdxs : (ts : List Ty) → Tup (Arg K) ts
  | [] => ()
  | _ :: ts => (.var ts.length, retIdxs ts)

/-- Relative de Bruijn offset of constant return tuple `v` inside `consts` (newest-first, matching
`pushTup`: `c :: cs` places `c` at offset `cs.length`). -/
def findConstOffset {rs : List Ty} : List (Tup Val rs) → Tup Val rs → Option Nat
  | [], _ => none
  | c :: cs, v =>
    if tupValBeq c v then some cs.length
    else findConstOffset cs v

/-- Build `TBlocks` for zero-parameter constant-return trampolines `{ jump exitIdx K }`. -/
def mkConstRetTBlocks (exitIdx : Nat) {rs : List Ty} :
    (consts : List (Tup Val rs)) → TBlocks rs (constRetSig consts)
  | [] => .nil
  | c :: cs => .cons (.jump exitIdx (tupOfImm c)) (mkConstRetTBlocks exitIdx cs)

mutual
/-- Rewrite every `.ret vs` inside `tf` into a jump to a matching shared constant-return trampoline
at `baseIdx + off` (when `vs` is all-immediate and in `consts`) or to `baseIdx + consts.length`
(the shared exit block) otherwise, shifting `baseIdx` across inner `group` binders. -/
def TFlat.mergeRetsAux (baseIdx : Nat) {rs : List Ty} (consts : List (Tup Val rs)) :
    TFlat rs → TFlat rs
  | .let_ op k => .let_ op (k.mergeRetsAux baseIdx consts)
  | .roAddr sym k => .roAddr sym (k.mergeRetsAux baseIdx consts)
  | .fnAddr sym k => .fnAddr sym (k.mergeRetsAux baseIdx consts)
  | .load t a k => .load t a (k.mergeRetsAux baseIdx consts)
  | .store v a k => .store v a (k.mergeRetsAux baseIdx consts)
  | .call f bs (hint := h) args k => .call f bs (hint := h) args (k.mergeRetsAux baseIdx consts)
  | .callTable tbl bs idx args k => .callTable tbl bs idx args (k.mergeRetsAux baseIdx consts)
  | .callInd fn bs args k => .callInd fn bs args (k.mergeRetsAux baseIdx consts)
  | .stackalloc size align ts body k =>
    .stackalloc size align ts body (k.mergeRetsAux baseIdx consts)
  | .jnz c t e => .jnz c (t.mergeRetsAux baseIdx consts) (e.mergeRetsAux baseIdx consts)
  | .jump j args => .jump j args
  | .ret vs =>
    match tupImm? vs with
    | some v =>
      match findConstOffset consts v with
      | some off => .jump (ts := []) (baseIdx + off) ()
      | none => .jump (baseIdx + consts.length) vs
    | none => .jump (baseIdx + consts.length) vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group (sig := sig) bodies k =>
    .group (bodies.mergeRetsAux (baseIdx + sig.length) consts)
      (k.mergeRetsAux (baseIdx + sig.length) consts)

/-- Block-list companion of `TFlat.mergeRetsAux`. -/
def TBlocks.mergeRetsAux (baseIdx : Nat) {rs : List Ty} (consts : List (Tup Val rs)) :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (b.mergeRetsAux baseIdx consts) (bs.mergeRetsAux baseIdx consts)
end

/-- Direct `TFlat` unified epilogue + constant-return trampoline merge. -/
def TFlat.mergeRets {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  if tflatRets tf ≥ 2 then
    let consts := sharedRetConsts tf
    .group (sig := rs :: constRetSig consts)
      (.cons (.ret (retIdxs rs)) (mkConstRetTBlocks consts.length consts))
      (tf.mergeRetsAux 0 consts)
  else
    tf

/-- Unified Epilogue & Constant-Return Trampoline Merging (`Func.mergeRets`): when a function has
`≥ 2` `.ret` sites, delegate to `TFlat.mergeRets` via `reifyFunc` / `denoteFunc`; single-return
(`retCount ≤ 1`) functions bypass rewriting without modifying the body. -/
def Func.mergeRets {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  if tflatRets tf ≥ 2 then
    denoteFunc tf.mergeRets
  else f

/-- Pre-`Legal` value-optimization core (`fold → canon → copy → gvn → copy → fold`). -/
def Func.earlyCore {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.fold (Func.copy (Func.gvn (Func.copy (Func.canon (Func.fold f)))))

/-- Pre-`Legal` mid-end (`Func.earlyOptWith`) parameterized by `OptConfig`. -/
def Func.earlyOptWith (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  if !cfg.enableEarly then Func.renorm f
  else
    let f0 := Func.earlyCore f
    let f1 :=
      if cfg.ifOpt && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f0)) then
        Func.ifOpt f0
      else f0
    let f2 := if cfg.simplifyGroup then Func.simplifyGroupFast f1 else f1
    let f3 := if cfg.peel then Func.peelFastWith cfg.peelBudget cfg.peelMaxSize f2 else f2
    let f4 :=
      if cfg.zeroPeel && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f3)) then
        Func.zeroPeelWith { peelBudget := cfg.zeroPeelBudget } f3
      else f3
    let f5 := Func.fold (Func.copy f4)
    let f6 :=
      if cfg.dceP then
        let rds :=
          if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f5) then 0 else cfg.dcePRounds
        Func.dceP f5 rds
      else f5
    Func.renorm f6

/-- Pre-`Legal` mid-end (`earlyOpt`): simplify source/inlined bodies, peel compact single-loop
functions, widen constant-fill loops / peel small single-iter loops (`ZeroPeel`), clean `.copy`
bindings and multi-round dead join parameters, and keep PHOAS closures flat via `Func.renorm`
for `Legal`. -/
def Func.earlyOpt {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.earlyOptWith {} f

/-- Post-`Legal` pre-`renorm` value core parameterized by `OptConfig`. -/
def Func.lateCorePreWith (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let f1 := Func.canon (Func.fold f)
  let f2 := if cfg.divConst then Func.divConst f1 else f1
  Func.copy f2

/-- Post-`Legal` pre-`renorm` value core (`fold → canon → divConst → copy`). -/
def Func.lateCorePre {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateCorePreWith {} f

/-- Post-`Legal` post-`renorm` memory/known-bits core parameterized by `OptConfig`. -/
def Func.lateCorePostWith (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let f1 := if cfg.memLoad then Func.memLoad f else f
  let f1g := if cfg.loadGather then Func.loadGather f1 else f1
  let f2 := if cfg.gvn then Func.gvn f1g else f1g
  let f3 := if cfg.assumeBits then Func.assumeBits f2 else f2
  Func.fold f3

/-- Post-`Legal` post-`renorm` memory/known-bits core (`memLoad → loadGather → gvn →
assumeBits → fold`). -/
def Func.lateCorePost {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateCorePostWith {} f

/-- Post-`Legal` value/memory optimization core (`fold → canon → divConst → copy → renorm →
memLoad → loadGather → gvn → assumeBits → fold`). -/
def Func.lateCore {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateCorePost (Func.renorm (Func.lateCorePre f))

/-- Target- and config-parameterized post-`Legal` CFG/cleanup pre-`licm` core. -/
def Func.lateCfgPreWithCfg (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let f1 := if cfg.ifOpt then Func.ifOptBits f else f
  let f2 := if cfg.simplifyGroup then Func.simplifyGroupFast f1 else f1
  let f3 := if cfg.assumeElim then Func.assumeElim f2 else f2
  let f4 := if cfg.deadLoadElim then Func.deadLoadElim f3 else f3
  let f5 := Func.fold f4
  let f5c :=
    if cfg.copyWiden && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f5)) then
      Func.copyWidenWith { useVec16 } f5
    else f5
  let f6 := if cfg.addrRange then Func.addrRangeOptWith foldAddrDisp f5c else f5c
  if cfg.gvn then Func.gvn f6 else f6

/-- Target-parameterized post-`Legal` CFG/cleanup pre-`licm` core (`ifOptBits →
simplifyGroupFast → assumeElim → deadLoadElim → fold → copyWidenWith → addrRangeOptWith → gvn`). -/
def Func.lateCfgPreWith (foldAddrDisp useVec16 : Bool) {as rs : List Ty}
    (f : Func as rs) : Func as rs :=
  Func.lateCfgPreWithCfg {} foldAddrDisp useVec16 f

/-- Post-`Legal` CFG/cleanup pre-`licm` core (`ifOptBits → simplifyGroupFast → assumeElim →
deadLoadElim → fold → copyWidenWith → addrRangeOpt → gvn`). -/
def Func.lateCfgPre {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateCfgPreWith false false f

/-- Config-parameterized post-`Legal` CFG/cleanup post-`licm` core (`licm → dceP`). -/
def Func.lateCfgPostWith (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let f1 :=
    if cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f)) then
      Func.licm f
    else f
  if cfg.dceP then
    let rds := if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f1) then 0 else cfg.dcePRounds
    Func.dceP f1 rds
  else f1

/-- Post-`Legal` CFG/cleanup post-`licm` core (`licm → dceP`). -/
def Func.lateCfgPost {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateCfgPostWith {} f

/-- Config-parameterized post-`Legal` tail (`licm → dceP → loopRotate`) before branch threading. -/
def Func.lateLoopRotateWith (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let f1 := Func.lateCfgPostWith cfg f
  if cfg.loopRotate && (!cfg.skipLeafLoopPasses || 0 < tflatLoops (reifyFunc f1)) then
    Func.loopRotate f1
  else f1

/-- Post-`Legal` tail (`licm → dceP → loopRotate`) prior to conditional branch threading. -/
def Func.lateLoopRotate {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateLoopRotateWith {} f

/-- Config- and plan-parameterized post-`tailDup` cleanup (`gvn → memLoad → licmPure → fold [→
pathCondOptWith p34? → fold] → dceP`) when looping or `tflatSize ≥ cfg.lateTailMinSize`. -/
def Func.lateTailCleanWithCfg (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  let loops := tflatLoops tf
  if loops > 0 || tflatSize tf ≥ cfg.lateTailMinSize then
    let f0 := denoteFunc tf
    let f1 := if cfg.gvn then Func.gvn f0 else f0
    let f2 := if cfg.memLoad then Func.memLoad f1 else f1
    let f3 :=
      if cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup tf) then Func.licmPure f2 else f2
    let f4 := Func.fold f3
    let f5 :=
      if cfg.pathCond && loops > 0 && tflatSize tf ≥ cfg.pathCondMinSize then
        Func.fold (Func.pathCondOptWith p34? f4)
      else f4
    let f6 :=
      if cfg.dceP then
        let rds := if cfg.skipLeafLoopPasses && !hasAnyGroup tf then 0 else cfg.dcePRounds
        Func.dceP f5 rds
      else f5
    Func.renorm f6
  else
    denoteFunc tf

/-- `Func.lateTailClean` parameterized by an optional precomputed `(p3, p4)` `CrossPlan` pair.
When `p34? = none`, reduces definitionally to `Func.lateTailClean f`. -/
def Func.lateTailCleanWith
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateTailCleanWithCfg {} p34? f

/-- Post-`tailDup` cleanup (`gvn → memLoad → licmPure → fold [→ pathCondOpt → fold] → dceP`) for
functions with loops or `tflatSize ≥ 32`. -/
def Func.lateTailClean {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateTailCleanWith none f

/-- Config- and plan-parameterized branch-threading, cleanup, tail-duplication, post-`tailDup`
cleanup, and shared-epilogue merge tail. -/
def Func.lateCondThreadWithCfg (cfg : OptConfig)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let f1 := if cfg.condThread then Func.condThreadLateOptWith p12? f else f
  let f2 := Func.fold f1
  let f3 :=
    if cfg.dceP then
      let rds := if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f2) then 0 else cfg.dcePRounds
      Func.dceP f2 rds
    else f2
  let f4 :=
    if cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f3)) then
      Func.tailDup f3
    else f3
  let f5 := Func.lateTailCleanWithCfg cfg p34? f4
  if cfg.mergeRets then Func.mergeRets f5 else f5

/-- `Func.lateCondThread` parameterized by optional precomputed `CrossPlan` pairs `p12?`
(before `tailDup`) and `p34?` (inside `lateTailClean`). Reduces definitionally to
`Func.lateCondThread f` when both are `none`. -/
def Func.lateCondThreadWith
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateCondThreadWithCfg {} p12? p34? f

/-- Post-`Legal` branch-threading, cleanup, tail-duplication, post-`tailDup` cleanup, and
shared-epilogue merge tail. -/
def Func.lateCondThread {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateCondThreadWith none none f

/-- Post-`Legal` CFG/cleanup core (`renorm → ifOptBits → simplifyGroupFast → assumeElim →
deadLoadElim → fold → addrRangeOpt → gvn → renorm → licm → dceP`). -/
def Func.lateCfg {as rs : List Ty} (f : Func as rs) : Func as rs :=
  Func.lateCfgPost (Func.renorm (Func.lateCfgPre (Func.renorm f)))

/-- Boxed `TFlat` stage wrapper keeping materialized `Func` closures out of LCNF eta-expansion. -/
structure OptStageBody (as rs : List Ty) where
  body : Func as rs

@[noinline] def renormOptStage {as rs : List Ty} (f : Func as rs) : OptStageBody as rs :=
  let tf := reifyFunc f
  ⟨denoteFunc tf⟩

@[noinline] def lateOptStageWith (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) :
    OptStageBody as rs :=
  if !cfg.enableLate then renormOptStage f
  else
    let s0 := renormOptStage (Func.lateCorePreWith cfg f)
    let s1 := renormOptStage (Func.lateCorePostWith cfg s0.body)
    let s2 := renormOptStage (Func.lateCfgPreWithCfg cfg false false s1.body)
    let s3 := renormOptStage (Func.lateCfgPostWith cfg s2.body)
    let s4 :=
      renormOptStage
        (if cfg.loopRotate && (!cfg.skipLeafLoopPasses || 0 < tflatLoops (reifyFunc s3.body)) then
          Func.loopRotate s3.body
        else s3.body)
    let s5 := renormOptStage (if cfg.condThread then Func.condThreadLateOpt s4.body else s4.body)
    let f6a := Func.fold s5.body
    let f6 :=
      if cfg.dceP then
        let rds :=
          if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f6a) then 0 else cfg.dcePRounds
        Func.dceP f6a rds
      else f6a
    let s6 := renormOptStage f6
    let s7 :=
      renormOptStage
        (if cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc s6.body)) then
          Func.tailDup s6.body
        else s6.body)
    let s8 := renormOptStage (Func.lateTailCleanWithCfg cfg none s7.body)
    renormOptStage (if cfg.mergeRets then Func.mergeRets s8.body else s8.body)

/-- Post-`Legal` mid-end (`lateOptWithCfg`) parameterized by `OptConfig`. -/
def Func.lateOptWithCfg (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  (lateOptStageWith cfg f).body

@[noinline] def lateOptStage {as rs : List Ty} (f : Func as rs) : OptStageBody as rs :=
  lateOptStageWith {} f

/-- Post-`Legal` mid-end (`lateOpt`): strength-reduce constant division, forward memory loads,
run machine-width `.bits` if-conversion (`ifOptBits`), clean up dead loads/blocks, reassociate
addresses and collapse range checks (`addrRangeOpt`), hoist loop-invariant pure operations
(`licm`), rotate header-tested loops (`loopRotate`), thread constant/known branches
(`condThreadLateOpt`), duplicate small join/tail blocks (`tailDup`), merge duplicate epilogues
(`mergeRets`), and clean up before `Rega`. -/
def Func.lateOpt {as rs : List Ty} (f : Func as rs) : Func as rs :=
  (lateOptStage f).body

theorem Func.mergeRets_eq {as rs : List Ty} (f : Func as rs) :
    Func.mergeRets f =
      let tf := reifyFunc f
      if tflatRets tf ≥ 2 then denoteFunc tf.mergeRets else f :=
  rfl

theorem Func.simplifyGroupFast_eq {as rs : List Ty} (f : Func as rs) :
    Func.simplifyGroupFast f =
      let tf := reifyFunc f
      if hasSimpGroup tf then
        denoteFunc (SgpImpl.simplifyGroupPlanFlat as tf)
      else denoteFunc tf :=
  rfl

theorem Func.peelFastWith_eq (budget maxSize : Nat) {as rs : List Ty} (f : Func as rs) :
    Func.peelFastWith budget maxSize f =
      let tf := reifyFunc f
      if 0 < tflatLoops tf && tflatLoops tf ≤ 1 && tflatSize tf ≤ maxSize then
        denoteFunc (Peel.peelFlat as tf budget)
      else denoteFunc tf :=
  rfl

theorem Func.peelFast_def {as rs : List Ty} (f : Func as rs) (budget : Nat := 24) :
    Func.peelFast f budget = Func.peelFastWith budget 40 f :=
  rfl

theorem Func.peelFast_eq {as rs : List Ty} (f : Func as rs) (budget : Nat := 24) :
    Func.peelFast f budget =
      let tf := reifyFunc f
      if 0 < tflatLoops tf && tflatLoops tf ≤ 1 && tflatSize tf ≤ 40 then
        denoteFunc (Peel.peelFlat as tf budget)
      else denoteFunc tf :=
  rfl

theorem Func.earlyCore_eq {as rs : List Ty} (f : Func as rs) :
    Func.earlyCore f =
      Func.fold (Func.copy (Func.gvn (Func.copy (Func.canon (Func.fold f))))) :=
  rfl

theorem Func.earlyOptWith_eq (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) :
    Func.earlyOptWith cfg f =
      if !cfg.enableEarly then Func.renorm f
      else
        let f0 := Func.earlyCore f
        let f1 :=
          if cfg.ifOpt && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f0)) then
            Func.ifOpt f0
          else f0
        let f2 := if cfg.simplifyGroup then Func.simplifyGroupFast f1 else f1
        let f3 := if cfg.peel then Func.peelFastWith cfg.peelBudget cfg.peelMaxSize f2 else f2
        let f4 :=
          if cfg.zeroPeel && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f3)) then
            Func.zeroPeelWith { peelBudget := cfg.zeroPeelBudget } f3
          else f3
        let f5 := Func.fold (Func.copy f4)
        let f6 :=
          if cfg.dceP then
            let rds :=
              if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f5) then 0 else cfg.dcePRounds
            Func.dceP f5 rds
          else f5
        Func.renorm f6 :=
  rfl

theorem Func.earlyOpt_eq {as rs : List Ty} (f : Func as rs) :
    Func.earlyOpt f = Func.earlyOptWith {} f :=
  rfl

theorem Func.lateCorePreWith_eq (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) :
    Func.lateCorePreWith cfg f =
      let f1 := Func.canon (Func.fold f)
      let f2 := if cfg.divConst then Func.divConst f1 else f1
      Func.copy f2 :=
  rfl

theorem Func.lateCorePre_def {as rs : List Ty} (f : Func as rs) :
    Func.lateCorePre f = Func.lateCorePreWith {} f :=
  rfl

theorem Func.lateCorePre_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateCorePre f = Func.copy (Func.divConst (Func.canon (Func.fold f))) :=
  rfl

theorem Func.lateCorePostWith_eq (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) :
    Func.lateCorePostWith cfg f =
      let f1 := if cfg.memLoad then Func.memLoad f else f
      let f1g := if cfg.loadGather then Func.loadGather f1 else f1
      let f2 := if cfg.gvn then Func.gvn f1g else f1g
      let f3 := if cfg.assumeBits then Func.assumeBits f2 else f2
      Func.fold f3 :=
  rfl

theorem Func.lateCorePost_def {as rs : List Ty} (f : Func as rs) :
    Func.lateCorePost f = Func.lateCorePostWith {} f :=
  rfl

theorem Func.lateCorePost_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateCorePost f =
      Func.fold (Func.assumeBits (Func.gvn (Func.loadGather (Func.memLoad f)))) :=
  rfl

theorem Func.lateCore_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateCore f =
      Func.fold (Func.assumeBits (Func.gvn (Func.loadGather (Func.memLoad (Func.renorm
        (Func.copy (Func.divConst (Func.canon (Func.fold f))))))))) :=
  rfl

theorem Func.lateCfgPreWithCfg_eq (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty} (f : Func as rs) :
    Func.lateCfgPreWithCfg cfg foldAddrDisp useVec16 f =
      let f1 := if cfg.ifOpt then Func.ifOptBits f else f
      let f2 := if cfg.simplifyGroup then Func.simplifyGroupFast f1 else f1
      let f3 := if cfg.assumeElim then Func.assumeElim f2 else f2
      let f4 := if cfg.deadLoadElim then Func.deadLoadElim f3 else f3
      let f5 := Func.fold f4
      let f5c :=
        if cfg.copyWiden && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f5)) then
          Func.copyWidenWith { useVec16 } f5
        else f5
      let f6 := if cfg.addrRange then Func.addrRangeOptWith foldAddrDisp f5c else f5c
      if cfg.gvn then Func.gvn f6 else f6 :=
  rfl

theorem Func.lateCfgPreWith_eq (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty} (f : Func as rs) :
    Func.lateCfgPreWith foldAddrDisp useVec16 f =
      Func.lateCfgPreWithCfg {} foldAddrDisp useVec16 f :=
  rfl

theorem Func.lateCfgPre_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateCfgPre f = Func.lateCfgPreWith false false f :=
  rfl

theorem Func.lateCfgPostWith_eq (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) :
    Func.lateCfgPostWith cfg f =
      let f1 :=
        if cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f)) then
          Func.licm f
        else f
      if cfg.dceP then
        let rds :=
          if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f1) then 0 else cfg.dcePRounds
        Func.dceP f1 rds
      else f1 :=
  rfl

theorem Func.lateCfgPost_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateCfgPost f = Func.lateCfgPostWith {} f :=
  rfl

theorem Func.lateLoopRotateWith_eq (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) :
    Func.lateLoopRotateWith cfg f =
      let f1 := Func.lateCfgPostWith cfg f
      if cfg.loopRotate && (!cfg.skipLeafLoopPasses || 0 < tflatLoops (reifyFunc f1)) then
        Func.loopRotate f1
      else f1 :=
  rfl

theorem Func.lateLoopRotate_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateLoopRotate f = Func.lateLoopRotateWith {} f :=
  rfl

theorem Func.lateTailCleanWithCfg_eq (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    Func.lateTailCleanWithCfg cfg p34? f =
      (let tf := reifyFunc f
       let loops := tflatLoops tf
       if loops > 0 || tflatSize tf ≥ cfg.lateTailMinSize then
         let f0 := denoteFunc tf
         let f1 := if cfg.gvn then Func.gvn f0 else f0
         let f2 := if cfg.memLoad then Func.memLoad f1 else f1
         let f3 :=
           if cfg.licm && (!cfg.skipLeafLoopPasses || hasAnyGroup tf) then Func.licmPure f2 else f2
         let f4 := Func.fold f3
         let f5 :=
           if cfg.pathCond && loops > 0 && tflatSize tf ≥ cfg.pathCondMinSize then
             Func.fold (Func.pathCondOptWith p34? f4)
           else f4
         let f6 :=
           if cfg.dceP then
             let rds := if cfg.skipLeafLoopPasses && !hasAnyGroup tf then 0 else cfg.dcePRounds
             Func.dceP f5 rds
           else f5
         Func.renorm f6
       else
         denoteFunc tf) :=
  rfl

theorem Func.lateTailCleanWith_eq
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    Func.lateTailCleanWith p34? f = Func.lateTailCleanWithCfg {} p34? f :=
  rfl

theorem Func.lateTailClean_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateTailClean f = Func.lateTailCleanWithCfg {} none f :=
  rfl

theorem Func.lateCondThreadWithCfg_eq (cfg : OptConfig)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    Func.lateCondThreadWithCfg cfg p12? p34? f =
      let f1 := if cfg.condThread then Func.condThreadLateOptWith p12? f else f
      let f2 := Func.fold f1
      let f3 :=
        if cfg.dceP then
          let rds :=
            if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f2) then 0 else cfg.dcePRounds
          Func.dceP f2 rds
        else f2
      let f4 :=
        if cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc f3)) then
          Func.tailDup f3
        else f3
      let f5 := Func.lateTailCleanWithCfg cfg p34? f4
      if cfg.mergeRets then Func.mergeRets f5 else f5 :=
  rfl

theorem Func.lateCondThreadWith_eq
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    Func.lateCondThreadWith p12? p34? f = Func.lateCondThreadWithCfg {} p12? p34? f :=
  rfl

theorem Func.lateCondThread_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateCondThread f = Func.lateCondThreadWithCfg {} none none f :=
  rfl

theorem Func.lateCfg_def {as rs : List Ty} (f : Func as rs) :
    Func.lateCfg f = Func.lateCfgPost (Func.renorm (Func.lateCfgPre (Func.renorm f))) :=
  rfl

theorem Func.lateCfg_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateCfg f =
      Func.lateCfgPostWith {} (Func.renorm
        (Func.lateCfgPreWithCfg {} false false (Func.renorm f))) :=
  rfl

theorem Func.lateOptWithCfg_eq (cfg : OptConfig) {as rs : List Ty} (f : Func as rs) :
    Func.lateOptWithCfg cfg f =
      if !cfg.enableLate then Func.renorm f
      else
        let s0 := Func.renorm (Func.lateCorePreWith cfg f)
        let s1 := Func.renorm (Func.lateCorePostWith cfg s0)
        let s2 := Func.renorm (Func.lateCfgPreWithCfg cfg false false s1)
        let s3 := Func.renorm (Func.lateCfgPostWith cfg s2)
        let s4 := Func.renorm
          (if cfg.loopRotate && (!cfg.skipLeafLoopPasses || 0 < tflatLoops (reifyFunc s3)) then
            Func.loopRotate s3
          else s3)
        let s5 := Func.renorm (if cfg.condThread then Func.condThreadLateOpt s4 else s4)
        let f6a := Func.fold s5
        let f6 :=
          if cfg.dceP then
            let rds :=
              if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f6a) then 0 else cfg.dcePRounds
            Func.dceP f6a rds
          else f6a
        let s6 := Func.renorm f6
        let s7 := Func.renorm
          (if cfg.tailDup && (!cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc s6)) then
            Func.tailDup s6
          else s6)
        let s8 := Func.renorm (Func.lateTailCleanWithCfg cfg none s7)
        Func.renorm (if cfg.mergeRets then Func.mergeRets s8 else s8) := by
  dsimp only [Func.lateOptWithCfg, lateOptStageWith, renormOptStage, Func.renorm]
  cases cfg.enableLate <;> rfl

theorem Func.lateOpt_eq {as rs : List Ty} (f : Func as rs) :
    Func.lateOpt f = Func.lateOptWithCfg {} f := by
  dsimp only [Func.lateOpt, lateOptStage, Func.lateOptWithCfg]

attribute [irreducible] Func.mergeRets Func.simplifyGroupFast Func.peelFastWith Func.peelFast
attribute [irreducible] Func.earlyCore Func.earlyOptWith Func.earlyOpt
attribute [irreducible] Func.lateCorePreWith Func.lateCorePre
attribute [irreducible] Func.lateCorePostWith Func.lateCorePost Func.lateCore
attribute [irreducible] Func.lateCfgPreWithCfg Func.lateCfgPreWith Func.lateCfgPre
attribute [irreducible] Func.lateCfgPostWith Func.lateCfgPost
attribute [irreducible] Func.lateLoopRotateWith Func.lateLoopRotate
attribute [irreducible] Func.lateTailCleanWithCfg Func.lateTailCleanWith Func.lateTailClean
attribute [irreducible] Func.lateCondThreadWithCfg Func.lateCondThreadWith Func.lateCondThread
attribute [irreducible] Func.lateCfg Func.lateOptWithCfg Func.lateOpt

/-- Renormalize a named function's body to flat canonical AST form once, preserving metadata. -/
def Fn.renorm (fn : Fn) : Fn :=
  let tf := reifyFunc fn.body
  ⟨fn.name, fn.as, fn.rs, denoteFunc tf⟩

/-- Run acyclic small-callee inlining on `M` and renormalize every function body. -/
def Module.optInline (M : Module) (maxSize : Nat := 40) : Module :=
  let M' := M.inline maxSize
  { M' with fns := M'.fns.map Fn.renorm }

/-- Run acyclic policy-driven inlining on `M` and renormalize every function body. -/
def Module.optInlinePolicy (M : Module) (policy : InlinePolicy := {}) : Module :=
  let M' := M.inlinePolicy policy
  { M' with fns := M'.fns.map Fn.renorm }

end LeanQbe.T
