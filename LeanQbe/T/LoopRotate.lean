module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.Flat
public import LeanQbe.T.OptFlatPlanKit

/-!
# CFG Loop Rotation Pass (`LeanQbe.T.LoopRotate`)

TFlat-canonical loop rotation pass transforming single-block `while`-style header-tested loops
`.group (sig := [ts]) (.cons b .nil) k` whose block body `b` begins with a short straight-line
header `H` (`let_` / `load` / chained `.test` prefix) ending in `.jnz c armT armE` where one arm
(`exitArm`) has `0` jumps back to the loop and the other arm (`contArm`) has `≥ 1` back-edges:

1. **`buildRotPlan`** (Phase 1, untrusted `O(N)` `TFlat` planner): scans `tf : TFlat rs` bottom-up
   tracking jump counts, subtree sizes, and referenced variable levels, selecting loops that fit
   within header, back-edge, and code-growth caps (`defaultRotConfig`). Projects minimal masks so
   dead header booleans/temporaries add zero extra block parameters on `loop_rot` (and wraps large
   or structured `exitArm`s into an outer 1-block join `.group` `exit_lbl` with minimal live
   parameters).
2. **`validateRotPlanFlat` / `rewriteRotWithFlat`** (Phase 2, verified `TFlat` validator &
   zero-shift single-pass rewriter): confirms header structure, `exitArm` absence of back-edges
   (`BoolL`), and liveness masks for dropped parameters, then rewrites entries and back-edges to
   evaluate `H` at each jump target so loops become bottom-tested (`jcc loop_rot`).
3. **`loopRotateFlat` / `Func.loopRotate` / `Fn.loopRotate`**: `TFlat`-canonical entry points
   (`Func.loopRotate f cfg := denoteFunc (loopRotateFlat as (reifyFunc f) cfg)`), skipping
   `rewriteRotWithFlat` immediately if `!plan.hasRot`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

namespace LoopRotate

open OptFlatPlanKit

attribute [local instance] Val.inhabited

/-- Type-erased label predicate marking outer labels (`true`) vs forbidden loop target (`false`). -/
abbrev BoolL : List Ty → Type := fun _ => Bool

/-- Build an all-`true` tuple of `BoolL` predicates matching `sig`. -/
def trueLabels : (sig : List (List Ty)) → Tup BoolL sig
  | [] => ()
  | _ :: sig => (true, trueLabels sig)

/-- Kernel-friendly decidable equality on `List Ty` built on `tyDecEq`. -/
def tysDecEq : (a b : List Ty) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h => by cases h)
  | _ :: _, [] => isFalse (fun h => by cases h)
  | a :: as, b :: bs =>
    match tyDecEq a b, tysDecEq as bs with
    | isTrue ha, isTrue hbs => isTrue (ha ▸ hbs ▸ rfl)
    | isFalse h, _ => isFalse (fun e => by cases e; exact h rfl)
    | _, isFalse h => isFalse (fun e => by cases e; exact h rfl)

/-! ## Loop rotation plan and heuristic configuration -/

/-- One straight-line operation in a duplicated loop header. -/
inductive HdrStep : Type
  | let_ (dts : List Ty)
  | load (t : Ty)
  | test (dir : Bool)
  deriving Repr, DecidableEq

/-- Parameter types bound by one header step. -/
@[reducible] def HdrStep.tys : HdrStep → List Ty
  | .let_ dts => dts
  | .load t => [t]
  | .test _ => []

/-- Straight-line loop header prefix prior to `.jnz`. -/
abbrev HdrPlan : Type := List HdrStep

/-- Count non-branch header steps (`let_` and `load`) in `hdr`. -/
def HdrPlan.hdrOps : HdrPlan → Nat
  | [] => 0
  | .test _ :: ss => HdrPlan.hdrOps ss
  | _ :: ss => 1 + HdrPlan.hdrOps ss

/-- Count chained `.test` branches in `hdr`. -/
def HdrPlan.hdrTests : HdrPlan → Nat
  | [] => 0
  | .test _ :: ss => 1 + HdrPlan.hdrTests ss
  | _ :: ss => HdrPlan.hdrTests ss

/-- How the non-looping exit arm of a rotated loop is emitted. -/
inductive ExitMode : Type
  | inline
  | wrap (xsMask : List Bool) (hMasks : List (List Bool))
  deriving Repr, DecidableEq

/-- Structural plan guiding verified loop rotation. -/
inductive RotPlan : Type
  | leaf
  | letP (k : RotPlan)
  | loadP (k : RotPlan)
  | storeP (k : RotPlan)
  | callP (k : RotPlan)
  | jnzP (t e : RotPlan)
  | groupKeep (bs : List RotPlan) (k : RotPlan)
  | groupRot (dir : Bool) (hdr : HdrPlan) (contMasks : List (List Bool))
      (exitMode : ExitMode) (contP exitP entryP : RotPlan)
  | groupRotJoin (dir : Bool) (hdr : HdrPlan) (contMasks : List (List Bool))
      (exitMode : ExitMode) (joinMask : List Bool) (joinP contP exitP entryP : RotPlan)
  deriving Repr

mutual
/-- True iff `p` performs at least one loop rotation. -/
def RotPlan.hasRot : RotPlan → Bool
  | .leaf => false
  | .letP k | .loadP k | .storeP k | .callP k => k.hasRot
  | .jnzP t e => t.hasRot || e.hasRot
  | .groupKeep bs k => RotPlan.listHasRot bs || k.hasRot
  | .groupRot .. | .groupRotJoin .. => true

/-- True iff any plan in `bs` performs a loop rotation. -/
def RotPlan.listHasRot : List RotPlan → Bool
  | [] => false
  | p :: ps => p.hasRot || RotPlan.listHasRot ps
end

/-- True iff `code` is pure, total, and non-trapping, so duplicating it in a rotated loop header
cannot introduce traps or floating-point nondeterminism. -/
def isSafeHdrOp : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .copy t => !t.hasFloat
  | _, _, .add t | _, _, .sub t | _, _, .mul t | _, _, .neg t => !t.hasFloat
  | _, _, .and t | _, _, .or t | _, _, .xor t | _, _, .not t | _, _, .ternlog t _ => !t.hasFloat
  | _, _, .shl t | _, _, .lshr t | _, _, .ashr t | _, _, .rotl t | _, _, .rotr t => !t.hasFloat
  | _, _, .fshl _ | _, _, .fshr _ => true
  | _, _, .bswap t => t.bswapOk
  | _, _, .clz _ | _, _, .cls _ | _, _, .rbit _ | _, _, .ctz _ | _, _, .popcnt _ => true
  | _, _, .cmp _ t _ _ => !t.hasFloat
  | _, _, .select t => !t.hasFloat
  | _, _, .blend t _ _ => !t.hasFloat
  | _, _, .zext m n => Nat.ble m n
  | _, _, .sext m n => Nat.ble m n
  | _, _, .trunc m n => Nat.ble n m
  | _, _, .ofBool _ => true
  | _, _, .addc _ | _, _, .subb _ | _, _, .umulw _ | _, _, .smulw _ => true
  | _, _, .mkpair _ _ | _, _, .unpair _ _ => true
  | _, _, .bitcast t u _ => !t.hasFloat && !u.hasFloat
  | _, _, .shufd t _ | _, _, .shufb t | _, _, .alignr t _ | _, _, .blendw t _ =>
    !t.hasFloat && t.size != 0 && t.size % 128 == 0
  | _, _, .sha256rnds2 | _, _, .sha256msg1 | _, _, .sha256msg2 => true
  | _, _, _ => false

/-- Size and duplication limits for loop rotation (`buildRotPlan`). -/
structure RotConfig where
  maxHdrOps : Nat := 6
  maxBackJumps : Nat := 16
  maxEntryJumps : Nat := 10
  inlineExitMax : Nat := 3
  dupBudget : Nat := 40
  maxContLiveVars : Nat := 16
  allowLoadHdr : Bool := true
  requireTailMajority : Bool := true
  maxJoinHdrOps : Nat := 12
  maxJoinHdrTests : Nat := 6
  joinDupBudget : Nat := 48
  maxHdrTests : Nat := 6
  maxTestExitSize : Nat := 6
  deriving Repr, DecidableEq

/-- Default loop-rotation configuration. -/
def defaultRotConfig : RotConfig := {}

/-! ## Masked signature and tuple plumbing -/

/-- Retain parameter types whose mask entry is `true` (missing entries default to `true`). -/
@[reducible] def filterTys : (ts : List Ty) → List Bool → List Ty
  | [], _ => []
  | t :: ts, bs => if bs.headD true then t :: filterTys ts bs.tail else filterTys ts bs.tail

/-- Concatenated masked signature over a header step list plus a tail signature. -/
@[reducible] def stepMasksSig : HdrPlan → List (List Bool) → List Ty → List Ty
  | [], _, tail => tail
  | s :: ss, ms, tail =>
    filterTys s.tys (ms.headD []) ++ stepMasksSig ss ms.tail tail

/-- Rotated loop-block signature (`contMasks` over header variables, keeping all loop `ts`). -/
@[reducible] def rotSig (hdr : HdrPlan) (contMasks : List (List Bool)) (ts : List Ty) :
    List Ty :=
  stepMasksSig hdr contMasks ts

/-- Factored exit-block signature (`hMasks` over header variables, `xsMask` over loop `ts`). -/
@[reducible] def exitSig (hdr : HdrPlan) (hMasks : List (List Bool))
    (xsMask : List Bool) (ts : List Ty) : List Ty :=
  stepMasksSig hdr hMasks (filterTys ts xsMask)

/-- Concatenate two heterogeneous tuples. -/
def tupAppend {f : Ty → Type} : {as bs : List Ty} → Tup f as → Tup f bs → Tup f (as ++ bs)
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, tupAppend xs ys)

/-- Split a concatenated heterogeneous tuple at prefix `as`. -/
def tupSplit {f : Ty → Type} :
    (as : List Ty) → {bs : List Ty} → Tup f (as ++ bs) → Tup f as × Tup f bs
  | [], _, ys => ((), ys)
  | _ :: as, _, (x, rest) =>
    let (xs, ys) := tupSplit as rest
    ((x, xs), ys)

/-- Optional operand binder enabling dead header/exit variables to be bound as `none`. -/
abbrev OptArg (V : Ty → Type) (t : Ty) : Type := Option (Arg V t)

/-- Flatten `Arg (OptArg V) t` into `Arg V t`, substituting `default` for dead `none` slots. -/
def flatOptArg {V : Ty → Type} {t : Ty} : Arg (OptArg V) t → Arg V t
  | .var (some a) => a
  | .var none => .imm default
  | .imm c => .imm c

/-- Map `flatOptArg` across an operand tuple. -/
abbrev flatOptArgs {V : Ty → Type} {ts : List Ty} :
    Tup (Arg (OptArg V)) ts → Tup (Arg V) ts :=
  tupMapArg fun _ => flatOptArg

/-- Flatten operands of an `Op (OptArg V) rs` into `Op V rs`. -/
def flatOptOp {V : Ty → Type} {rs : List Ty} (op : Op (OptArg V) rs) : Op V rs :=
  ⟨op.code, flatOptArgs op.args⟩

/-- Lift concrete operands `Tup (Arg V) ts` into all-`some` `OptArg` binders. -/
def someArgsToOpt {V : Ty → Type} : {ts : List Ty} → Tup (Arg V) ts → Tup (OptArg V) ts
  | [], () => ()
  | _ :: _, (a, as) => (some a, someArgsToOpt as)

/-- Lift concrete variables `Tup V ts` into all-`some` `OptArg` binders. -/
def someVarsToOpt {V : Ty → Type} : {ts : List Ty} → Tup V ts → Tup (OptArg V) ts
  | [], () => ()
  | _ :: _, (v, vs) => (some (.var v), someVarsToOpt vs)

/-- Select masked operands from `Tup (Arg V) ts`. -/
def tupSelectArgs {V : Ty → Type} :
    (ts : List Ty) → (bs : List Bool) → Tup (Arg V) ts → Tup (Arg V) (filterTys ts bs)
  | [], _, () => ()
  | _ :: ts, bs, (a, as) =>
    if h : bs.headD true = true then by
      simpa only [filterTys, h, ↓reduceIte] using (a, tupSelectArgs ts bs.tail as)
    else by
      simpa only [filterTys, h, Bool.false_eq_true, ↓reduceIte] using tupSelectArgs ts bs.tail as

/-- Widen masked live variables `Tup V (filterTys ts bs)` into `Tup (OptArg V) ts`. -/
def tupWiden {V : Ty → Type} :
    (ts : List Ty) → (bs : List Bool) → Tup V (filterTys ts bs) → Tup (OptArg V) ts
  | [], _, _ => ()
  | _ :: ts, bs, ys =>
    if h : bs.headD true = true then
      let ys' : V _ × Tup V (filterTys ts bs.tail) := by
        simpa only [filterTys, h, ↓reduceIte] using ys
      (some (.var ys'.1), tupWiden ts bs.tail ys'.2)
    else
      let ys' : Tup V (filterTys ts bs.tail) := by
        simpa only [filterTys, h, Bool.false_eq_true, ↓reduceIte] using ys
      (none, tupWiden ts bs.tail ys')

/-- Pointwise boolean union of two masks padded/truncated to `ts.length` (missing entries default
to `true`, matching `filterTys` and `tupSelectArgs`). -/
def maskOrFor : List Ty → List Bool → List Bool → List Bool
  | [], _, _ => []
  | _ :: ts, as, bs => (as.headD true || bs.headD true) :: maskOrFor ts as.tail bs.tail

/-- True iff every position of `ts` kept by `sub` is also kept by `sup` (missing entries default
to `true`). -/
def maskSubset : List Ty → List Bool → List Bool → Bool
  | [], _, _ => true
  | _ :: ts, sub, sup => (!(sub.headD true) || sup.headD true) && maskSubset ts sub.tail sup.tail

/-- Materialize `OptArg` variables into `Arg`s, substituting `.imm default` for `none`. -/
def optVarsToArgs {V : Ty → Type} : {ts : List Ty} → Tup (OptArg V) ts → Tup (Arg V) ts
  | [], () => ()
  | _ :: _, (o, os) => (flatOptArg (.var o), optVarsToArgs os)

/-- Split trailing `tail` variables from `stepMasksSig hdr ms tail`. -/
def splitTail {V : Ty → Type} {tail : List Ty} :
    (hdr : HdrPlan) → (ms : List (List Bool)) →
    Tup V (stepMasksSig hdr ms tail) → Tup V tail
  | [], _, xs => xs
  | st :: ss, ms, params =>
    let (_, rest) := tupSplit (filterTys st.tys (ms.headD [])) params
    splitTail ss ms.tail rest

/-! ## Phase 2: Verified `TFlat` validator & zero-shift rewriter -/

/-- Check that every masked-out variable position `[lvl .. lvl + ts.length)` is absent from `s`. -/
def checkDeadMask (lvl : Nat) (s : Trie Unit) : (ts : List Ty) → List Bool → Bool
  | [], _ => true
  | _ :: ts, bs =>
    (bs.headD true || !(s.find? lvl).isSome) && checkDeadMask (lvl + 1) s ts bs.tail

/-- Check dead masks across every step of `hdr : HdrPlan` starting at level `lvl`. -/
def checkDeadStepMasks (lvl : Nat) (s : Trie Unit) : HdrPlan → List (List Bool) → Bool
  | [], _ => true
  | st :: ss, ms =>
    checkDeadMask lvl s st.tys (ms.headD []) &&
      checkDeadStepMasks (lvl + st.tys.length) s ss ms.tail

/-- Total parameter count bound by a header plan. -/
def hdrStepCount : HdrPlan → Nat
  | [] => 0
  | s :: ss => s.tys.length + hdrStepCount ss

/-- Sentinel plan in a validated `contP` arm preserving a cold back-jump to the shared loop
header block (`lHdr`) instead of duplicating the loop header along that edge. -/
abbrev keepJumpPlan : RotPlan := .jnzP .leaf .leaf

/-- True when `.groupRot` uses partial tail-edge mode (`contMasks.length > hdr.length`), emitting
a 2-block loop `[rotSig, ts]` with shared cold header block `ts`. -/
def isPartialMasks (hdr : HdrPlan) (contMasks : List (List Bool)) : Bool :=
  hdr.length < contMasks.length

/-- Output-level-based `TFlat` label payload for zero-shift loop rotation. -/
inductive RotLFlat (rs : List Ty) : List Ty → Type
  | keep {ts : List Ty} (outLbl : Nat) : RotLFlat rs ts
  | expand {ts : List Ty} (f : Nat → Nat → Tup (Arg K) ts → TFlat rs) : RotLFlat rs ts
  | expandOrKeep {ts : List Ty} (f : Nat → Nat → Tup (Arg K) ts → TFlat rs) (lHdr : Nat) :
      RotLFlat rs ts
  | dead {ts : List Ty} : RotLFlat rs ts

/-- Wrap outer output label levels into `RotLFlat.keep`. -/
def wrapKeepLabelsFlat {rs : List Ty} :
    {sig : List (List Ty)} → Tup KL sig → Tup (RotLFlat rs) sig
  | [], () => ()
  | _ :: _, (l, ls) => (.keep l, wrapKeepLabelsFlat ls)

mutual
/-- Validate a `.leaf` `TFlat` subtree (collecting live variable levels and rejecting `false`
jump targets). -/
def validateLeafFlat {rs : List Ty} :
    TFlat rs → Nat → Nat → Trie ((ts : List Ty) × BoolL ts) → Option (Trie Unit)
  | .let_ (ts := ts) op k, nv, inLD, inLE => do
    let s ← validateLeafFlat k (nv + ts.length) inLD inLE
    pure (addArgKeys (levelArgs nv op.args) s)
  | .roAddr _ k, nv, inLD, inLE | .fnAddr _ k, nv, inLD, inLE =>
    validateLeafFlat k (nv + 1) inLD inLE
  | .load _ a k, nv, inLD, inLE => do
    let s ← validateLeafFlat k (nv + 1) inLD inLE
    pure (addArgKey (levelArg nv a) s)
  | .store v a k, nv, inLD, inLE => do
    let s ← validateLeafFlat k nv inLD inLE
    pure (addArgKey (levelArg nv v) (addArgKey (levelArg nv a) s))
  | .call _ bs args k _, nv, inLD, inLE => do
    let s ← validateLeafFlat k (nv + bs.length) inLD inLE
    pure (addArgKeys (levelArgs nv args) s)
  | .callTable _ bs idx args k, nv, inLD, inLE => do
    let s ← validateLeafFlat k (nv + bs.length) inLD inLE
    pure (addArgKey (levelArg nv idx) (addArgKeys (levelArgs nv args) s))
  | .callInd fn bs args k, nv, inLD, inLE => do
    let s ← validateLeafFlat k (nv + bs.length) inLD inLE
    pure (addArgKey (levelArg nv fn) (addArgKeys (levelArgs nv args) s))
  | .jnz c t e, nv, inLD, inLE => do
    let st ← validateLeafFlat t nv inLD inLE
    let se ← validateLeafFlat e nv inLD inLE
    pure (addArgKey (levelArg nv c) (trieUnion st se))
  | .jump (ts := ts) j args, nv, inLD, inLE =>
    match resolveLabel inLD inLE ts j with
    | some true => pure (addArgKeys (levelArgs nv args) .empty)
    | _ => none
  | .ret vs, nv, _, _ => pure (addArgKeys (levelArgs nv vs) .empty)
  | .exit _ args, nv, _, _ => pure (addArgKeys (levelArgs nv args) .empty)
  | .hlt, _, _, _ => pure .empty
  | .group (sig := sig) bs k, nv, inLD, inLE => do
    let inLD' := inLD + sig.length
    let inLE' := insertTupEnv inLD inLE (trueLabels sig)
    let sb ← validateLeafBFlat bs nv inLD' inLE'
    let sk ← validateLeafFlat k nv inLD' inLE'
    pure (trieUnion sb sk)
  | .stackalloc _ _ ts body k, nv, inLD, inLE => do
    let sb ← validateLeafFlat body (nv + 1) 1 (Trie.empty.insert 0 ⟨ts, true⟩)
    let sk ← validateLeafFlat k (nv + ts.length) inLD inLE
    pure (trieUnion sb sk)

/-- Block-list companion of `validateLeafFlat`. -/
def validateLeafBFlat {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig →
    Nat → Nat → Trie ((ts : List Ty) × BoolL ts) → Option (Trie Unit)
  | _, .nil, _, _, _ => pure .empty
  | _, .cons (ts := ts) b bs, nv, inLD, inLE => do
    let s ← validateLeafFlat b (nv + ts.length) inLD inLE
    let ss ← validateLeafBFlat bs nv inLD inLE
    pure (trieUnion s ss)
end

/-- Validate a header prefix `hdr` ending in `.jnz` directly on `TFlat`, returning
`(hdrVars, armT, armE, nvAfter)`. -/
def validateHdrFlat {rs : List Ty} :
    HdrPlan → TFlat rs → Nat → Nat → Trie ((ts : List Ty) × BoolL ts) →
    Option (Trie Unit × TFlat rs × TFlat rs × Nat)
  | [], .jnz c t e, nv, _, _ => pure (addArgKey (levelArg nv c) .empty, t, e, nv)
  | .let_ dts :: ss, .let_ (ts := dts') op k, nv, inLD, inLE =>
    match tysDecEq dts dts' with
    | isTrue _ =>
      if isSafeHdrOp op.code then do
        let (s, t, e, nv') ← validateHdrFlat ss k (nv + dts.length) inLD inLE
        pure (addArgKeys (levelArgs nv op.args) s, t, e, nv')
      else none
    | isFalse _ => none
  | .load t :: ss, .load t' a k, nv, inLD, inLE =>
    match tyDecEq t t' with
    | isTrue _ => do
      let (s, te, ee, nv') ← validateHdrFlat ss k (nv + 1) inLD inLE
      pure (addArgKey (levelArg nv a) s, te, ee, nv')
    | isFalse _ => none
  | .test tdir :: ss, .jnz c t e, nv, inLD, inLE => do
    let contArm := if tdir then t else e
    let exitArm := if tdir then e else t
    let sx ← validateLeafFlat exitArm nv inLD inLE
    let (s, armT, armE, nv') ← validateHdrFlat ss contArm nv inLD inLE
    pure (addArgKey (levelArg nv c) (trieUnion sx s), armT, armE, nv')
  | _, _, _, _, _ => none

/-- Match a single-block `.group [tsJoin] (.cons joinBody .nil) hdrBody` in `TFlat`. -/
def asSingleJoinGroup {rs : List Ty} :
    TFlat rs → Option (List Ty × TFlat rs × TFlat rs)
  | .group (sig := jSig) joinBs hdrBody =>
    match jSig with
    | tsJoin :: jSig' =>
      match jSig' with
      | [] =>
        match joinBs with
        | .cons joinBody jb' =>
          match jb' with
          | .nil => some ⟨tsJoin, joinBody, hdrBody⟩
      | _ :: _ => none
    | [] => none
  | .let_ _ _ | .roAddr _ _ | .fnAddr _ _ | .load _ _ _ | .store _ _ _ | .call _ _ _ _ _
  | .callTable _ _ _ _ _ | .callInd _ _ _ _ | .jnz _ _ _ | .jump _ _ | .ret _ | .exit _ _
  | .hlt | .stackalloc _ _ _ _ _ => none

/-- Validate a `RotPlan` structurally on `TFlat` (structurally recursive on `RotPlan`). -/
def validateRotPlanWithFlat {rs : List Ty} (allowHdr : Bool) :
    RotPlan → TFlat rs → Nat → Nat → Trie ((ts : List Ty) × BoolL ts) → Option (Trie Unit)
  | .leaf, tf, nv, inLD, inLE => validateLeafFlat tf nv inLD inLE
  | .letP p, .let_ (ts := ts) op k, nv, inLD, inLE => do
    let s ← validateRotPlanWithFlat allowHdr p k (nv + ts.length) inLD inLE
    pure (addArgKeys (levelArgs nv op.args) s)
  | .loadP p, .roAddr _ k, nv, inLD, inLE | .loadP p, .fnAddr _ k, nv, inLD, inLE =>
    validateRotPlanWithFlat allowHdr p k (nv + 1) inLD inLE
  | .loadP p, .load _ a k, nv, inLD, inLE => do
    let s ← validateRotPlanWithFlat allowHdr p k (nv + 1) inLD inLE
    pure (addArgKey (levelArg nv a) s)
  | .storeP p, .store v a k, nv, inLD, inLE => do
    let s ← validateRotPlanWithFlat allowHdr p k nv inLD inLE
    pure (addArgKey (levelArg nv v) (addArgKey (levelArg nv a) s))
  | .callP p, .call _ bs args k _, nv, inLD, inLE => do
    let s ← validateRotPlanWithFlat allowHdr p k (nv + bs.length) inLD inLE
    pure (addArgKeys (levelArgs nv args) s)
  | .callP p, .callTable _ bs idx args k, nv, inLD, inLE => do
    let s ← validateRotPlanWithFlat allowHdr p k (nv + bs.length) inLD inLE
    pure (addArgKey (levelArg nv idx) (addArgKeys (levelArgs nv args) s))
  | .callP p, .callInd fn bs args k, nv, inLD, inLE => do
    let s ← validateRotPlanWithFlat allowHdr p k (nv + bs.length) inLD inLE
    pure (addArgKey (levelArg nv fn) (addArgKeys (levelArgs nv args) s))
  | .jnzP tp ep, .jnz c t e, nv, inLD, inLE => do
    let st ← validateRotPlanWithFlat allowHdr tp t nv inLD inLE
    let se ← validateRotPlanWithFlat allowHdr ep e nv inLD inLE
    pure (addArgKey (levelArg nv c) (trieUnion st se))
  | .jnzP .leaf .leaf, .jump (ts := ts) j args, nv, inLD, inLE =>
    if allowHdr then
      match resolveLabel inLD inLE ts j with
      | some true => pure (addArgKeys (levelArgs nv args) .empty)
      | _ => none
    else none
  | .groupKeep bsP kP, .group (sig := sig) bs k, nv, inLD, inLE => do
    let inLD' := inLD + sig.length
    let inLE' := insertTupEnv inLD inLE (trueLabels sig)
    let sb ← validateKeepBFlat allowHdr bsP bs nv inLD' inLE'
    let sk ← validateRotPlanWithFlat allowHdr kP k nv inLD' inLE'
    pure (trieUnion sb sk)
  | .groupRot dir hdr contMasks exitMode contP exitP entryP,
    .group bs k, nv, inLD, inLE =>
    match bs with
    | .cons (ts := ts) b bs' =>
      match bs' with
      | .nil => do
        let nv0 := nv + ts.length
        let inLD' := inLD + 1
        let inLE_T := inLE.insert inLD ⟨ts, true⟩
        let inLE_F := inLE.insert inLD ⟨ts, false⟩
        let (sh, armTF, armEF, _) ← validateHdrFlat hdr b nv0 inLD' inLE_F
        let armCont := if dir then armTF else armEF
        let armExit := if dir then armEF else armTF
        let isPart := isPartialMasks hdr contMasks
        let sc ← validateRotPlanWithFlat (allowHdr || isPart) contP armCont
          (nv0 + hdrStepCount hdr) inLD' inLE_T
        let sx ← validateRotPlanWithFlat allowHdr exitP armExit
          (nv0 + hdrStepCount hdr) inLD' inLE_F
        let se ← validateRotPlanWithFlat allowHdr entryP k nv inLD' inLE_T
        if !checkDeadStepMasks nv0 sc hdr contMasks then none
        else match exitMode with
        | .inline => pure (trieUnion sh (trieUnion sc (trieUnion sx se)))
        | .wrap xsMask hMasks =>
          if checkDeadMask nv sx ts xsMask && checkDeadStepMasks nv0 sx hdr hMasks then
            pure (trieUnion sh (trieUnion sc (trieUnion sx se)))
          else none
      | .cons _ _ => none
    | .nil => none
  | .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP,
    .group bs k, nv, inLD, inLE =>
    match bs with
    | .cons (ts := ts) b bs' =>
      match bs' with
      | .nil =>
        match asSingleJoinGroup b with
        | some ⟨tsJoin, joinBody, hdrBody⟩ => do
          let nv0 := nv + ts.length
          let inLD_j := inLD + 1
          let inLD_b := inLD + 2
          let inLE_T := inLE.insert inLD ⟨ts, true⟩
          let inLE_F := inLE.insert inLD ⟨ts, false⟩
          let inLE_JT := inLE_T.insert inLD_j ⟨tsJoin, true⟩
          let inLE_JF := inLE_F.insert inLD_j ⟨tsJoin, true⟩
          let inLE_DF := inLE_F.insert inLD_j ⟨tsJoin, false⟩
          let sj ← validateRotPlanWithFlat allowHdr joinP joinBody
            (nv0 + tsJoin.length) inLD_b inLE_DF
          if !checkDeadMask nv sj ts joinMask then none
          else do
            let (sh, armTF, armEF, _) ← validateHdrFlat hdr hdrBody nv0 inLD_b inLE_JF
            let armCont := if dir then armTF else armEF
            let armExit := if dir then armEF else armTF
            let isPart := isPartialMasks hdr contMasks
            let sc ← validateRotPlanWithFlat (allowHdr || isPart) contP armCont
              (nv0 + hdrStepCount hdr) inLD_b inLE_JT
            let sx ← validateRotPlanWithFlat allowHdr exitP armExit
              (nv0 + hdrStepCount hdr) inLD_b inLE_JF
            let se ← validateRotPlanWithFlat allowHdr entryP k nv inLD_j inLE_T
            if !checkDeadStepMasks nv0 sc hdr contMasks then none
            else match exitMode with
            | .inline => pure (trieUnion sh (trieUnion sj (trieUnion sc (trieUnion sx se))))
            | .wrap xsMask hMasks =>
              if checkDeadMask nv sx ts xsMask &&
                  checkDeadStepMasks nv0 sx hdr hMasks &&
                  maskSubset ts joinMask xsMask then
                pure (trieUnion sh (trieUnion sj (trieUnion sc (trieUnion sx se))))
              else none
        | none => none
      | .cons _ _ => none
    | .nil => none
  | .jnzP bp kp, .stackalloc _ _ ts body k, nv, inLD, inLE => do
    let sb ← validateRotPlanWithFlat false bp body (nv + 1) 1 (Trie.empty.insert 0 ⟨ts, true⟩)
    let sk ← validateRotPlanWithFlat allowHdr kp k (nv + ts.length) inLD inLE
    pure (trieUnion sb sk)
  | _, _, _, _, _ => none
where
  /-- Block-list companion of `validateRotPlanWithFlat`. -/
  validateKeepBFlat {rs : List Ty} (allowHdr : Bool) :
      List RotPlan → {sig : List (List Ty)} → TBlocks rs sig →
      Nat → Nat → Trie ((ts : List Ty) × BoolL ts) → Option (Trie Unit)
    | [], _, .nil, _, _, _ => pure .empty
    | p :: ps, _, .cons (ts := ts) b bs, nv, inLD, inLE => do
      let s ← validateRotPlanWithFlat allowHdr p b (nv + ts.length) inLD inLE
      let ss ← validateKeepBFlat allowHdr ps bs nv inLD inLE
      pure (trieUnion s ss)
    | _, _, _, _, _, _ => none

/-- Check `plan : RotPlan` structurally against `tf : TFlat rs` at parameter depth `nv`. -/
def validateRotPlanFlat {rs : List Ty} (plan : RotPlan) (tf : TFlat rs) (nv : Nat) :
    Option (Trie Unit) :=
  validateRotPlanWithFlat false plan tf nv 0 .empty

mutual
/-- Native `TFlat` identity flattening rewriter for `.leaf` subtrees. -/
def flatExprFlat {rs : List Ty} :
    TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) →
    Nat → Trie ((ts : List Ty) × RotLFlat rs ts) → Nat → Nat → TFlat rs
  | .let_ (ts := ts) op k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let op' : Op K ts := ⟨op.code, idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE op.args))⟩
    let xs := Tup.levels ts outVD
    .let_ op'
      (flatExprFlat k (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + ts.length) outLD)
  | .roAddr sym k, inVD, inVE, inLD, inLE, outVD, outLD =>
    .roAddr sym
      (flatExprFlat k (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
        inLD inLE (outVD + 1) outLD)
  | .fnAddr sym k, inVD, inVE, inLD, inLE, outVD, outLD =>
    .fnAddr sym
      (flatExprFlat k (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
        inLD inLE (outVD + 1) outLD)
  | .load t a k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let a' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))
    .load t a'
      (flatExprFlat k (inVD + 1) (inVE.insert inVD ⟨t, some (.var outVD)⟩)
        inLD inLE (outVD + 1) outLD)
  | .store v a k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let v' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE v))
    let a' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))
    .store v' a' (flatExprFlat k inVD inVE inLD inLE outVD outLD)
  | .call f bs (hint := h) args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let args' := idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))
    let xs := Tup.levels bs outVD
    .call f bs (hint := h) args'
      (flatExprFlat k (inVD + bs.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + bs.length) outLD)
  | .callTable tbl bs idx args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let idx' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE idx))
    let args' := idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))
    let xs := Tup.levels bs outVD
    .callTable tbl bs idx' args'
      (flatExprFlat k (inVD + bs.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + bs.length) outLD)
  | .callInd fn bs args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let fn' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE fn))
    let args' := idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))
    let xs := Tup.levels bs outVD
    .callInd fn' bs args'
      (flatExprFlat k (inVD + bs.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + bs.length) outLD)
  | .jnz c t e, inVD, inVE, inLD, inLE, outVD, outLD =>
    let c' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE c))
    .jnz c'
      (flatExprFlat t inVD inVE inLD inLE outVD outLD)
      (flatExprFlat e inVD inVE inLD inLE outVD outLD)
  | .jump (ts := ts) j args, inVD, inVE, inLD, inLE, outVD, outLD =>
    let args' := flatOptArgs (resolveEnvArgs inVD inVE args)
    match resolveLabel inLD inLE ts j with
    | some (.keep l) => .jump (idxLabel outLD l) (idxArgs outVD args')
    | some (.expand f) | some (.expandOrKeep f _) => f outVD outLD args'
    | some .dead | none => .hlt
  | .ret vs, inVD, inVE, _, _, outVD, _ =>
    .ret (idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE vs)))
  | .exit f args, inVD, inVE, _, _, outVD, _ =>
    .exit f (idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args)))
  | .hlt, _, _, _, _, _, _ => .hlt
  | .group (sig := sig) bs k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let wrapped := wrapKeepLabelsFlat (rs := rs) (Tup.levels sig outLD)
    let inLD' := inLD + sig.length
    let inLE' := insertTupEnv inLD inLE wrapped
    let outLD' := outLD + sig.length
    .group
      (flatBlocksFlat bs inVD inVE inLD' inLE' outVD outLD')
      (flatExprFlat k inVD inVE inLD' inLE' outVD outLD')
  | .stackalloc size align ts body k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let xs := Tup.levels ts outVD
    .stackalloc size align ts
      (flatExprFlat body (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
        1 (Trie.empty.insert 0 ⟨ts, .keep 0⟩) (outVD + 1) 1)
      (flatExprFlat k (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + ts.length) outLD)

/-- Block-list companion of `flatExprFlat`. -/
def flatBlocksFlat {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Trie ((t : Ty) × OptArg K t) →
    Nat → Trie ((ts : List Ty) × RotLFlat rs ts) → Nat → Nat → TBlocks rs sig
  | _, .nil, _, _, _, _, _, _ => .nil
  | _, .cons (ts := ts) b bs, inVD, inVE, inLD, inLE, outVD, outLD =>
    let xs := Tup.levels ts outVD
    .cons
      (flatExprFlat b (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + ts.length) outLD)
      (flatBlocksFlat bs inVD inVE inLD inLE outVD outLD)
end

/-- Peel header steps `hdr` on `TFlat`, binding live block parameters (`none` for masked-out slots)
to reach either `contArm` (`wantCont = true`) or `exitArm` (`wantCont = false`). -/
def hdrPeelFlat {rs tail : List Ty} (dir wantCont : Bool) :
    (hdr : HdrPlan) → (ms : List (List Bool)) →
    Tup K (stepMasksSig hdr ms tail) →
    TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) →
    Option (TFlat rs × Nat × Trie ((t : Ty) × OptArg K t))
  | [], _, _, .jnz _ armT armE, inVD, inVE =>
    some (if wantCont == dir then armT else armE, inVD, inVE)
  | .let_ dts :: ss, ms, params, .let_ (ts := dts') _ k, inVD, inVE =>
    match tysDecEq dts dts' with
    | isTrue rfl =>
      let (stepLive, rest) := tupSplit (filterTys dts (ms.headD [])) params
      let ys : Tup (OptArg K) dts := tupWiden dts (ms.headD []) stepLive
      hdrPeelFlat dir wantCont ss ms.tail rest k (inVD + dts.length) (insertTupEnv inVD inVE ys)
    | isFalse _ => none
  | .load t :: ss, ms, params, .load t' _ k, inVD, inVE =>
    match tyDecEq t t' with
    | isTrue rfl =>
      let (stepLive, rest) := tupSplit (filterTys [t] (ms.headD [])) params
      let y1 : OptArg K t := (tupWiden [t] (ms.headD []) stepLive).1
      hdrPeelFlat dir wantCont ss ms.tail rest k (inVD + 1) (inVE.insert inVD ⟨t, y1⟩)
    | isFalse _ => none
  | .test tdir :: ss, ms, params, .jnz _ armT armE, inVD, inVE =>
    hdrPeelFlat dir wantCont ss ms.tail params (if tdir then armT else armE) inVD inVE
  | _, _, _, _, _, _ => none

/-- Emit header `hdr` directly on `TFlat`, collecting masked continuation and exit tuples via CPS
and terminating with `.jnz` invoking `kC` and `kX`. -/
def hdrEmitFlat {rs tailC tailX : List Ty}
    (dir : Bool) (tailCArgs : Tup (Arg K) tailC) (tailXArgs : Tup (Arg K) tailX) :
    (hdr : HdrPlan) → (cMs xMs : List (List Bool)) →
    TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) →
    Nat → Trie ((ts : List Ty) × RotLFlat rs ts) → Nat → Nat →
    (Nat → Tup (Arg K) (stepMasksSig hdr cMs tailC) → TFlat rs) →
    (TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) → Nat →
      Tup (Arg K) (stepMasksSig hdr xMs tailX) → TFlat rs) →
    TFlat rs
  | [], _, _, .jnz c armT armE, inVD, inVE, _, _, outVD, _, kC, kX =>
    let c' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE c))
    if dir then .jnz c' (kC outVD tailCArgs) (kX armE inVD inVE outVD tailXArgs)
    else .jnz c' (kX armT inVD inVE outVD tailXArgs) (kC outVD tailCArgs)
  | .let_ dts :: ss, cMs, xMs, .let_ (ts := dts') op k,
    inVD, inVE, inLD, inLE, outVD, outLD, kC, kX =>
    match tysDecEq dts dts' with
    | isTrue rfl =>
      let op' : Op K dts :=
        ⟨op.code, idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE op.args))⟩
      let ys := Tup.levels dts outVD
      .let_ op'
        (hdrEmitFlat dir tailCArgs tailXArgs ss cMs.tail xMs.tail k
          (inVD + dts.length) (insertTupEnv inVD inVE (someVarsToOpt ys))
          inLD inLE (outVD + dts.length) outLD
          (fun od rest =>
            kC od (tupAppend (tupSelectArgs dts (cMs.headD []) (toArgTup ys)) rest))
          (fun ex iv ie od rest =>
            kX ex iv ie od
              (tupAppend (tupSelectArgs dts (xMs.headD []) (toArgTup ys)) rest)))
    | isFalse _ => .hlt
  | .load t :: ss, cMs, xMs, .load t' a k,
    inVD, inVE, inLD, inLE, outVD, outLD, kC, kX =>
    match tyDecEq t t' with
    | isTrue rfl =>
      let a' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))
      let as1 : Tup (Arg K) [t] := (.var outVD, ())
      .load t a'
        (hdrEmitFlat dir tailCArgs tailXArgs ss cMs.tail xMs.tail k
          (inVD + 1) (inVE.insert inVD ⟨t, some (.var outVD)⟩)
          inLD inLE (outVD + 1) outLD
          (fun od rest =>
            kC od (tupAppend (tupSelectArgs [t] (cMs.headD []) as1) rest))
          (fun ex iv ie od rest =>
            kX ex iv ie od
              (tupAppend (tupSelectArgs [t] (xMs.headD []) as1) rest)))
    | isFalse _ => .hlt
  | .test tdir :: ss, cMs, xMs, .jnz c armT armE,
    inVD, inVE, inLD, inLE, outVD, outLD, kC, kX =>
    let c' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE c))
    let kRec (armCont : TFlat rs) :=
      hdrEmitFlat dir tailCArgs tailXArgs ss cMs.tail xMs.tail armCont
        inVD inVE inLD inLE outVD outLD kC kX
    if tdir then .jnz c' (kRec armT) (flatExprFlat armE inVD inVE inLD inLE outVD outLD)
    else .jnz c' (flatExprFlat armT inVD inVE inLD inLE outVD outLD) (kRec armE)
  | _, _, _, _, _, _, _, _, _, _, _, _ => .hlt

/-- Rewrite a validated `TFlat` expression structurally following `plan : RotPlan` with zero AST
shifts (structurally recursive on `RotPlan`). -/
def rewriteRotWithFlat {rs : List Ty} (allowHdr : Bool) :
    RotPlan → TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) →
    Nat → Trie ((ts : List Ty) × RotLFlat rs ts) → Nat → Nat → TFlat rs
  | .leaf, tf, inVD, inVE, inLD, inLE, outVD, outLD =>
    flatExprFlat tf inVD inVE inLD inLE outVD outLD
  | .letP p, .let_ (ts := ts) op k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let op' : Op K ts := ⟨op.code, idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE op.args))⟩
    let xs := Tup.levels ts outVD
    .let_ op'
      (rewriteRotWithFlat allowHdr p k
        (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + ts.length) outLD)
  | .loadP p, .roAddr sym k, inVD, inVE, inLD, inLE, outVD, outLD =>
    .roAddr sym
      (rewriteRotWithFlat allowHdr p k (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
        inLD inLE (outVD + 1) outLD)
  | .loadP p, .fnAddr sym k, inVD, inVE, inLD, inLE, outVD, outLD =>
    .fnAddr sym
      (rewriteRotWithFlat allowHdr p k (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
        inLD inLE (outVD + 1) outLD)
  | .loadP p, .load t a k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let a' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))
    .load t a'
      (rewriteRotWithFlat allowHdr p k (inVD + 1) (inVE.insert inVD ⟨t, some (.var outVD)⟩)
        inLD inLE (outVD + 1) outLD)
  | .storeP p, .store v a k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let v' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE v))
    let a' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))
    .store v' a' (rewriteRotWithFlat allowHdr p k inVD inVE inLD inLE outVD outLD)
  | .callP p, .call f bs (hint := h) args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let args' := idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))
    let xs := Tup.levels bs outVD
    .call f bs (hint := h) args'
      (rewriteRotWithFlat allowHdr p k
        (inVD + bs.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + bs.length) outLD)
  | .callP p, .callTable tbl bs idx args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let idx' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE idx))
    let args' := idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))
    let xs := Tup.levels bs outVD
    .callTable tbl bs idx' args'
      (rewriteRotWithFlat allowHdr p k
        (inVD + bs.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + bs.length) outLD)
  | .callP p, .callInd fn bs args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let fn' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE fn))
    let args' := idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))
    let xs := Tup.levels bs outVD
    .callInd fn' bs args'
      (rewriteRotWithFlat allowHdr p k
        (inVD + bs.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + bs.length) outLD)
  | .jnzP tp ep, .jnz c t e, inVD, inVE, inLD, inLE, outVD, outLD =>
    let c' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE c))
    .jnz c'
      (rewriteRotWithFlat allowHdr tp t inVD inVE inLD inLE outVD outLD)
      (rewriteRotWithFlat allowHdr ep e inVD inVE inLD inLE outVD outLD)
  | .jnzP .leaf .leaf, .jump (ts := ts) j args, inVD, inVE, inLD, inLE, outVD, outLD =>
    if allowHdr then
      let args' := idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))
      match resolveLabel inLD inLE ts j with
      | some (.expandOrKeep _ lHdr) => .jump (idxLabel outLD lHdr) args'
      | some (.expand f) => f outVD outLD (flatOptArgs (resolveEnvArgs inVD inVE args))
      | some (.keep l) => .jump (idxLabel outLD l) args'
      | some .dead | none => .hlt
    else .hlt
  | .groupKeep bsP kP, .group (sig := sig) bs k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let wrapped := wrapKeepLabelsFlat (rs := rs) (Tup.levels sig outLD)
    let inLD' := inLD + sig.length
    let inLE' := insertTupEnv inLD inLE wrapped
    let outLD' := outLD + sig.length
    .group
      (rewriteKeepBFlat allowHdr bsP bs inVD inVE inLD' inLE' outVD outLD')
      (rewriteRotWithFlat allowHdr kP k inVD inVE inLD' inLE' outVD outLD')
  | .groupRot dir hdr contMasks exitMode contP exitP entryP,
    .group bs k, inVD, inVE, inLD, inLE, outVD, outLD =>
    match bs with
    | .cons (ts := ts) b bs' =>
      match bs' with
      | .nil =>
        let inLD_b := inLD + 1
        let inLE_dead := inLE.insert inLD ⟨ts, .dead⟩
        let emitLoop (outLD_l : Nat)
            (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs) : TFlat rs :=
          if isPartialMasks hdr contMasks then
            let J_rot := outLD_l
            let J_hdr := outLD_l + 1
            let outLD' := outLD_l + 2
            let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
            let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
            let xs := splitTail hdr contMasks rotParams
            let b0 := match hdrPeelFlat dir true hdr contMasks rotParams b
                (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
              | some (arm, iv', ie') =>
                rewriteRotWithFlat true contP arm iv' ie'
                  inLD_b (inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrCont J_rot) J_hdr⟩)
                  outVD_b0 outLD'
              | none => .hlt
            let hdrParams := Tup.levels ts outVD
            let b1 := mkHdrCont J_rot (outVD + ts.length) outLD' (toArgTup hdrParams)
            .group (sig := [rotSig hdr contMasks ts, ts])
              (.cons b0 (.cons b1 .nil))
              (rewriteRotWithFlat allowHdr entryP k inVD inVE
                inLD_b (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
          else
            let J_rot := outLD_l
            let outLD' := outLD_l + 1
            let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
            let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
            let xs := splitTail hdr contMasks rotParams
            let b0 := match hdrPeelFlat dir true hdr contMasks rotParams b
                (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
              | some (arm, iv', ie') =>
                rewriteRotWithFlat allowHdr contP arm iv' ie'
                  inLD_b (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩)
                  outVD_b0 outLD'
              | none => .hlt
            .group (sig := [rotSig hdr contMasks ts])
              (.cons b0 .nil)
              (rewriteRotWithFlat allowHdr entryP k inVD inVE
                inLD_b (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
        match exitMode with
        | .inline =>
          emitLoop outLD fun J_rot curVD curLD args =>
            hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] b
              (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
              inLD_b inLE_dead curVD curLD
              (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
              (fun ex iv ie od _ =>
                rewriteRotWithFlat allowHdr exitP ex iv ie inLD_b inLE_dead od curLD)
        | .wrap xsMask hMasks =>
          let J_exit := outLD
          let outLD_w := outLD + 1
          let exitParams := Tup.levels (exitSig hdr hMasks xsMask ts) outVD
          let outVD_ex := outVD + (exitSig hdr hMasks xsMask ts).length
          let xsTail := splitTail hdr hMasks exitParams
          let xsOpt := tupWiden ts xsMask xsTail
          let exitBlk := match hdrPeelFlat dir false hdr hMasks exitParams b
              (inVD + ts.length) (insertTupEnv inVD inVE xsOpt) with
            | some (arm, iv', ie') =>
              rewriteRotWithFlat allowHdr exitP arm iv' ie' inLD_b inLE_dead outVD_ex outLD_w
            | none => .hlt
          .group (sig := [exitSig hdr hMasks xsMask ts])
            (.cons exitBlk .nil)
            (emitLoop outLD_w fun J_rot curVD curLD args =>
              hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks b
                (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                inLD_b inLE_dead curVD curLD
                (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                (fun _ _ _ od exArgs => .jump (idxLabel curLD J_exit) (idxArgs od exArgs)))
      | .cons _ _ => .hlt
    | .nil => .hlt
  | .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP,
    .group bs k, inVD, inVE, inLD, inLE, outVD, outLD =>
    match bs with
    | .cons (ts := ts) b bs' =>
      match bs' with
      | .nil =>
        match asSingleJoinGroup b with
        | some ⟨tsJoin, joinBody, hdrBody⟩ =>
          let joinParams := Tup.levels (filterTys ts joinMask ++ tsJoin) outVD
          let (xsLive, joinVars) := tupSplit (filterTys ts joinMask) joinParams
          let xsOpt := tupWiden ts joinMask xsLive
          let inLD_j := inLD + 1
          let inLD_b := inLD + 2
          let inLE_dead := inLE.insert inLD ⟨ts, .dead⟩
          let inLE_jDead := inLE_dead.insert inLD_j ⟨tsJoin, .dead⟩
          let outVD_j := outVD + (filterTys ts joinMask ++ tsJoin).length
          let outLD_loop := outLD + 1
          let joinBlk := rewriteRotWithFlat allowHdr joinP joinBody
            (inVD + ts.length + tsJoin.length)
            (insertTupEnv (inVD + ts.length) (insertTupEnv inVD inVE xsOpt)
              (someVarsToOpt joinVars))
            inLD_b inLE_jDead outVD_j outLD_loop
          let mkJoinFlat (args : Tup (Arg K) ts) : RotLFlat rs tsJoin :=
            .expand fun od ld joinArgs =>
              .jump (idxLabel ld outLD)
                (idxArgs od (tupAppend (tupSelectArgs ts joinMask args) joinArgs))
          let emitLoop (outLD_l : Nat)
              (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs) : TFlat rs :=
            if isPartialMasks hdr contMasks then
              let J_rot := outLD_l
              let J_hdr := outLD_l + 1
              let outLD' := outLD_l + 2
              let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
              let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
              let xs := splitTail hdr contMasks rotParams
              let xsArgs := toArgTup xs
              let b0 := match hdrPeelFlat dir true hdr contMasks rotParams hdrBody
                  (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                | some (arm, iv', ie') =>
                  rewriteRotWithFlat true contP arm iv' ie' inLD_b
                    ((inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrCont J_rot) J_hdr⟩).insert
                      inLD_j ⟨tsJoin, mkJoinFlat xsArgs⟩)
                    outVD_b0 outLD'
                | none => .hlt
              let hdrParams := Tup.levels ts outVD
              let b1 := mkHdrCont J_rot (outVD + ts.length) outLD' (toArgTup hdrParams)
              .group (sig := [rotSig hdr contMasks ts, ts])
                (.cons b0 (.cons b1 .nil))
                (rewriteRotWithFlat allowHdr entryP k inVD inVE
                  inLD_j (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
            else
              let J_rot := outLD_l
              let outLD' := outLD_l + 1
              let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
              let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
              let xs := splitTail hdr contMasks rotParams
              let xsArgs := toArgTup xs
              let b0 := match hdrPeelFlat dir true hdr contMasks rotParams hdrBody
                  (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
                | some (arm, iv', ie') =>
                  rewriteRotWithFlat allowHdr contP arm iv' ie' inLD_b
                    ((inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩).insert
                      inLD_j ⟨tsJoin, mkJoinFlat xsArgs⟩)
                    outVD_b0 outLD'
                | none => .hlt
              .group (sig := [rotSig hdr contMasks ts])
                (.cons b0 .nil)
                (rewriteRotWithFlat allowHdr entryP k inVD inVE
                  inLD_j (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
          let bodyAfterJoin := match exitMode with
            | .inline =>
              emitLoop outLD_loop fun J_rot curVD curLD args =>
                let inLE_h := inLE_dead.insert inLD_j ⟨tsJoin, mkJoinFlat args⟩
                hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr contMasks [] hdrBody
                  (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                  inLD_b inLE_h curVD curLD
                  (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                  (fun ex iv ie od _ =>
                    rewriteRotWithFlat allowHdr exitP ex iv ie inLD_b inLE_h od curLD)
            | .wrap xsMask hMasks =>
              let J_exit := outLD_loop
              let outLD_w := outLD_loop + 1
              let exitParams := Tup.levels (exitSig hdr hMasks xsMask ts) outVD
              let outVD_ex := outVD + (exitSig hdr hMasks xsMask ts).length
              let xsTail := splitTail hdr hMasks exitParams
              let xsOptE := tupWiden ts xsMask xsTail
              let inLE_hx :=
                inLE_dead.insert inLD_j ⟨tsJoin, mkJoinFlat (optVarsToArgs xsOptE)⟩
              let exitBlk := match hdrPeelFlat dir false hdr hMasks exitParams hdrBody
                  (inVD + ts.length) (insertTupEnv inVD inVE xsOptE) with
                | some (arm, iv', ie') =>
                  rewriteRotWithFlat allowHdr exitP arm iv' ie' inLD_b inLE_hx outVD_ex outLD_w
                | none => .hlt
              .group (sig := [exitSig hdr hMasks xsMask ts])
                (.cons exitBlk .nil)
                (emitLoop outLD_w fun J_rot curVD curLD args =>
                  let inLE_h := inLE_dead.insert inLD_j ⟨tsJoin, mkJoinFlat args⟩
                  hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                    dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks hdrBody
                    (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                    inLD_b inLE_h curVD curLD
                    (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                    (fun _ _ _ od exArgs => .jump (idxLabel curLD J_exit) (idxArgs od exArgs)))
          .group (sig := [filterTys ts joinMask ++ tsJoin])
            (.cons joinBlk .nil) bodyAfterJoin
        | none => .hlt
      | .cons _ _ => .hlt
    | .nil => .hlt
  | .jnzP bp kp, .stackalloc size align ts body k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let xs := Tup.levels ts outVD
    .stackalloc size align ts
      (rewriteRotWithFlat false bp body (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
        1 (Trie.empty.insert 0 ⟨ts, .keep 0⟩) (outVD + 1) 1)
      (rewriteRotWithFlat allowHdr kp k (inVD + ts.length)
        (insertTupEnv inVD inVE (someVarsToOpt xs)) inLD inLE (outVD + ts.length) outLD)
  | _, _, _, _, _, _, _, _ => .hlt
where
  /-- Block-list companion of `rewriteRotWithFlat`. -/
  rewriteKeepBFlat {rs : List Ty} (allowHdr : Bool) :
      List RotPlan → {sig : List (List Ty)} → TBlocks rs sig → Nat → Trie ((t : Ty) × OptArg K t) →
      Nat → Trie ((ts : List Ty) × RotLFlat rs ts) → Nat → Nat → TBlocks rs sig
    | [], _, bs, inVD, inVE, inLD, inLE, outVD, outLD =>
      flatBlocksFlat bs inVD inVE inLD inLE outVD outLD
    | p :: ps, _, .cons (ts := ts) b bs, inVD, inVE, inLD, inLE, outVD, outLD =>
      let xs := Tup.levels ts outVD
      .cons
        (rewriteRotWithFlat allowHdr p b
          (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
          inLD inLE (outVD + ts.length) outLD)
        (rewriteKeepBFlat allowHdr ps bs inVD inVE inLD inLE outVD outLD)
    | _ :: _, _, .nil, _, _, _, _, _, _ => .nil

/-! ## Phase 1: Untrusted linear-time `TFlat` planner (`buildRotPlan`) -/

/-- Sorted sparse map `(depth, count)` tracking jump counts to enclosing labels. -/
abbrev JumpCounts := List (Nat × Nat)

/-- Insert `(d₁, c₁)` merged with `cont` (the recursive merge on the left tail) into sorted
`JumpCounts` by structural recursion. -/
def mergeJumpsInsert (d₁ c₁ : Nat) (cont : JumpCounts → JumpCounts) :
    JumpCounts → JumpCounts
  | [] => (d₁, c₁) :: cont []
  | (d₂, c₂) :: ys =>
    if d₁ < d₂ then (d₁, c₁) :: cont ((d₂, c₂) :: ys)
    else if d₂ < d₁ then (d₂, c₂) :: mergeJumpsInsert d₁ c₁ cont ys
    else (d₁, c₁ + c₂) :: cont ys

/-- Sum two `JumpCounts` maps in `O(#entries)` via pure structural recursion. -/
def mergeJumps : JumpCounts → JumpCounts → JumpCounts
  | [], ys => ys
  | (d₁, c₁) :: xs, ys => mergeJumpsInsert d₁ c₁ (mergeJumps xs) ys

/-- Shift jump counts outward across a `sig.length`-label `.group` binder. -/
def shiftJumps (n : Nat) (jc : JumpCounts) : JumpCounts :=
  jc.filterMap fun (d, c) => if d < n then none else some (d - n, c)

/-- Query jump count to relative label index `d`. -/
def getJumpCount (d : Nat) : JumpCounts → Nat
  | [] => 0
  | (d', c) :: rest => if d' == d then c else if d' < d then getJumpCount d rest else 0

/-- Pre-jnz arm snapshot captured during bottom-up `TFlat` analysis. -/
structure ArmSnap where
  plan : RotPlan
  size : Nat
  noGroup : Bool
  hasMemOrCall : Bool
  live : Trie Unit
  jumps : JumpCounts
  condJumps : JumpCounts

/-- Chained / straight-line header candidate captured bottom-up before reaching `.group`. -/
structure HdrCand where
  hdr : HdrPlan
  hdrOps : Nat
  hdrTests : Nat
  testExitJumps : JumpCounts
  testExitSize : Nat
  armT : ArmSnap
  armE : ArmSnap

/-- Cached summary of a single-block `.group (sig := [tsJoin]) (.cons joinBlk .nil) hdrBody`
propagated bottom-up so an enclosing loop `.group` inspects `joinBlk` and `hdrBody`'s join
candidates in `O(1)` without re-traversing either subtree. -/
structure JoinGroupInfo where
  joinPlan : RotPlan
  joinLive : Trie Unit
  joinJumps : JumpCounts
  hdrCands : List HdrCand

/-- Bottom-up analysis summary per `TFlat` subtree. -/
structure PlanInfo where
  plan : RotPlan
  hasRot : Bool
  size : Nat
  noGroup : Bool
  hasMemOrCall : Bool
  live : Trie Unit
  jumps : JumpCounts
  condJumps : JumpCounts
  cands : List HdrCand
  joinGroup? : Option JoinGroupInfo

/-- Record `TFlat` index operands (converted via `nv` into de Bruijn levels) into `s`. -/
def addIdxArgs (nv : Nat) : {ts : List Ty} → Tup (Arg K) ts → Trie Unit → Trie Unit
  | [], (), s => s
  | _ :: _, (.var idx, rest), s =>
    let s' := addIdxArgs nv rest s
    if idx < nv then s'.insert (nv - 1 - idx) () else s'
  | _ :: _, (.imm _, rest), s => addIdxArgs nv rest s

/-- Compute per-parameter liveness mask for `[lvl .. lvl + len)` against `s`. -/
def liveMaskOf (lvl len : Nat) (s : Trie Unit) : List Bool :=
  match len with
  | 0 => []
  | n + 1 => (s.find? lvl).isSome :: liveMaskOf (lvl + 1) n s

/-- Compute liveness masks per header step starting at `lvl`. -/
def hdrMasksOf (lvl : Nat) (s : Trie Unit) : HdrPlan → List (List Bool)
  | [] => []
  | st :: ss => liveMaskOf lvl st.tys.length s :: hdrMasksOf (lvl + st.tys.length) s ss

/-- Count `true` bits across a list of boolean masks. -/
def countTrues (ms : List (List Bool)) : Nat :=
  ms.foldl (fun acc m => m.foldl (fun a b => if b then a + 1 else a) acc) 0

mutual
/-- Whether `tf` contains at least one `.jump` targeting label index `tgt`. -/
def hasBackJump {rs : List Ty} : Nat → TFlat rs → Bool
  | tgt, .let_ _ k | tgt, .roAddr _ k | tgt, .fnAddr _ k | tgt, .load _ _ k | tgt, .store _ _ k
  | tgt, .call _ _ _ k _ | tgt, .callTable _ _ _ _ k | tgt, .callInd _ _ _ k
  | tgt, .stackalloc _ _ _ _ k =>
    hasBackJump tgt k
  | tgt, .jnz _ t e => hasBackJump tgt t || hasBackJump tgt e
  | tgt, .jump j _ => j == tgt
  | _, .ret _ | _, .exit _ _ | _, .hlt => false
  | tgt, .group (sig := sig) bs k =>
    hasBackJumpB (tgt + sig.length) bs || hasBackJump (tgt + sig.length) k

/-- Block-list companion for `hasBackJump`. -/
def hasBackJumpB {rs : List Ty} : {sig : List (List Ty)} → Nat → TBlocks rs sig → Bool
  | _, _, .nil => false
  | _, tgt, .cons b bs => hasBackJump tgt b || hasBackJumpB tgt bs
end

mutual
/-- Count `.jump` occurrences targeting label `tgt` inside `tf`. -/
def countBackJumps {rs : List Ty} : Nat → TFlat rs → Nat
  | tgt, .let_ _ k | tgt, .roAddr _ k | tgt, .fnAddr _ k | tgt, .load _ _ k | tgt, .store _ _ k
  | tgt, .call _ _ _ k _ | tgt, .callTable _ _ _ _ k | tgt, .callInd _ _ _ k
  | tgt, .stackalloc _ _ _ _ k =>
    countBackJumps tgt k
  | tgt, .jnz _ t e => countBackJumps tgt t + countBackJumps tgt e
  | tgt, .jump j _ => if j == tgt then 1 else 0
  | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | tgt, .group (sig := sig) bs k =>
    countBackJumpsB (tgt + sig.length) bs + countBackJumps (tgt + sig.length) k

/-- Block-list companion for `countBackJumps`. -/
def countBackJumpsB {rs : List Ty} : {sig : List (List Ty)} → Nat → TBlocks rs sig → Nat
  | _, _, .nil => 0
  | _, tgt, .cons b bs => countBackJumps tgt b + countBackJumpsB tgt bs
end

/-- Peel `hdr` down a `TFlat` loop body and extract the `contArm` subtree (`dir = true` -> `t`,
`dir = false` -> `e`). -/
def peelTFlatHdr {rs : List Ty} : HdrPlan → Bool → TFlat rs → Option (TFlat rs)
  | [], dir, .jnz _ t e => some (if dir then t else e)
  | .let_ _ :: ss, dir, .let_ _ k => peelTFlatHdr ss dir k
  | .load _ :: ss, dir, .load _ _ k => peelTFlatHdr ss dir k
  | .test tdir :: ss, dir, .jnz _ t e => peelTFlatHdr ss dir (if tdir then t else e)
  | _, _, _ => none

/-- Wrap `child` in `ctor` if any keep-mark or rotation lies below it; else collapse to `.leaf`. -/
def wrapStepPlan (ctor : RotPlan → RotPlan) (child : RotPlan) (kp : Nat) : RotPlan :=
  if kp > 0 || child.hasRot then ctor child else .leaf

mutual
/-- Rewrite `plan` over `tf` (`contArm`), replacing direct `.jnz` cold early-`continue` back-edges
(whose sibling arm still jumps to `tgt`) with `keepJumpPlan`, returning
`(plan', expCount, keepCount)`. -/
def markColdContJumps {rs : List Ty} (tgt : Nat) :
    TFlat rs → RotPlan → RotPlan × Nat × Nat
  | .let_ _ k, p =>
    let pk := match p with | .letP q => q | _ => .leaf
    let (k', e, kp) := markColdContJumps tgt k pk
    (wrapStepPlan .letP k' kp, e, kp)
  | .roAddr _ k, p | .fnAddr _ k, p | .load _ _ k, p =>
    let pk := match p with | .loadP q => q | _ => .leaf
    let (k', e, kp) := markColdContJumps tgt k pk
    (wrapStepPlan .loadP k' kp, e, kp)
  | .store _ _ k, p =>
    let pk := match p with | .storeP q => q | _ => .leaf
    let (k', e, kp) := markColdContJumps tgt k pk
    (wrapStepPlan .storeP k' kp, e, kp)
  | .call _ _ _ k _, p =>
    let pk := match p with | .callP q => q | _ => .leaf
    let (k', e, kp) := markColdContJumps tgt k pk
    (wrapStepPlan .callP k' kp, e, kp)
  | .callTable _ _ _ _ k, p | .callInd _ _ _ k, p =>
    let pk := match p with | .callP q => q | _ => .leaf
    let (k', e, kp) := markColdContJumps tgt k pk
    (wrapStepPlan .callP k' kp, e, kp)
  | .stackalloc _ _ _ _ k, p =>
    let (pb, pk) := match p with | .jnzP b1 k1 => (b1, k1) | _ => (.leaf, .leaf)
    let (k', e, kp) := markColdContJumps tgt k pk
    let p' := if kp > 0 || pb.hasRot || k'.hasRot then .jnzP pb k' else .leaf
    (p', e, kp)
  | .jnz _ t e, p =>
    let (pt, pe) := match p with | .jnzP t1 e1 => (t1, e1) | _ => (.leaf, .leaf)
    let isJT := match t with | .jump j _ => j == tgt | _ => false
    let isJE := match e with | .jump j _ => j == tgt | _ => false
    let (t', et, kt) :=
      if isJT && hasBackJump tgt e then (keepJumpPlan, 0, 1)
      else markColdContJumps tgt t pt
    let (e', ee, ke) :=
      if isJE && hasBackJump tgt t then (keepJumpPlan, 0, 1)
      else markColdContJumps tgt e pe
    let kp := kt + ke
    let p' := if kp > 0 || t'.hasRot || e'.hasRot then .jnzP t' e' else .leaf
    (p', et + ee, kp)
  | .jump j _, _ => (.leaf, if j == tgt then 1 else 0, 0)
  | .ret _, _ | .exit _ _, _ | .hlt, _ => (.leaf, 0, 0)
  | .group (sig := [_]) (.cons b' .nil) k,
    .groupRot dir' hdr' cm' xm' contP' exitP' entryP' =>
    let (k', ek, kk) := markColdContJumps (tgt + 1) k entryP'
    let expB := countBackJumps (tgt + 1) b'
    (.groupRot dir' hdr' cm' xm' contP' exitP' k', expB + ek, kk)
  | .group (sig := [_]) (.cons b' .nil) k,
    .groupRotJoin dir' hdr' cm' xm' jm' joinP' contP' exitP' entryP' =>
    let (k', ek, kk) := markColdContJumps (tgt + 1) k entryP'
    let expB := countBackJumps (tgt + 1) b'
    (.groupRotJoin dir' hdr' cm' xm' jm' joinP' contP' exitP' k', expB + ek, kk)
  | .group (sig := sig) bs k, p =>
    let (bsP0, kP0) := match p with | .groupKeep b kp => (b, kp) | _ => ([], .leaf)
    let (bsP', eb, kb) := markColdContJumpsB (tgt + sig.length) bs bsP0
    let (k', ek, kk) := markColdContJumps (tgt + sig.length) k kP0
    let kp := kb + kk
    let p' :=
      if kp > 0 || RotPlan.listHasRot bsP' || k'.hasRot then .groupKeep bsP' k' else .leaf
    (p', eb + ek, kp)

/-- Block-list companion for `markColdContJumps`. -/
def markColdContJumpsB {rs : List Ty} (tgt : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → List RotPlan → List RotPlan × Nat × Nat
  | _, .nil, _ => ([], 0, 0)
  | _, .cons b bs, ps =>
    let p0 := ps.headD .leaf
    let (b', eb, kb) := markColdContJumps tgt b p0
    let (bs', ebs, kbs) := markColdContJumpsB tgt bs ps.tail
    (b' :: bs', eb + ebs, kb + kbs)
end

/-- Shared full/partial tail-edge rotation cost/legality chooser parameterized over loop label
`loopLbl`, outer-jump shift `outerShift`, duplication cap `budget`, exit-mask adjustment
`adjustXsMask`, peel target `peelTarget`, and plan constructor `mkPlan`. -/
def decideRotCore {rs : List Ty} (cfg : RotConfig) (ts : List Ty) (nv loopLbl outerShift : Nat)
    (budget : Nat) (adjustXsMask : List Bool → List Bool) (peelTarget : TFlat rs)
    (cand : HdrCand) (infoK : PlanInfo)
    (mkPlan : Bool → List (List Bool) → ExitMode → ArmSnap → ArmSnap → RotPlan → RotPlan) :
    Option RotPlan :=
  let hasLd := cand.hdr.any fun | .load _ => true | _ => false
  if !cfg.allowLoadHdr && hasLd then none
  else if getJumpCount loopLbl cand.testExitJumps != 0 then none
  else
  let ti := cand.armT
  let ei := cand.armE
  let jT := getJumpCount loopLbl ti.jumps
  let jE := getJumpCount loopLbl ei.jumps
  let dir? : Option Bool :=
    if jT > 0 && jE == 0 then some true
    else if jE > 0 && jT == 0 then some false
    else none
  match dir? with
  | none => none
  | some dir =>
    let backJumps := if dir then jT else jE
    let contInfo := if dir then ti else ei
    let exitInfo := if dir then ei else ti
    let entryJumps := getJumpCount 0 infoK.jumps
    let condBack := getJumpCount loopLbl contInfo.condJumps
    let minContSz := if hasLd && cand.hdrTests == 0 then 1 else 2
    let sameExitTarget :=
      cand.hdrTests == 0 ||
        (cand.testExitJumps.isEmpty && exitInfo.jumps.isEmpty) ||
        match cand.testExitJumps, exitInfo.jumps with
        | [(l1, _)], [(l2, _)] => l1 == l2
        | _, _ => false
    if !sameExitTarget || entryJumps == 0 || entryJumps > cfg.maxEntryJumps then none
    else if backJumps == 0 || contInfo.size < minContSz then none
    else
      let nv0 := nv + ts.length
      let contMasks := hdrMasksOf nv0 contInfo.live cand.hdr
      if countTrues contMasks > cfg.maxContLiveVars then none
      else
        let useWrap := exitInfo.size > cfg.inlineExitMax || !exitInfo.noGroup ||
          !(shiftJumps outerShift exitInfo.jumps).isEmpty
        let exitMode :=
          if useWrap then
            .wrap (adjustXsMask (liveMaskOf nv ts.length exitInfo.live))
              (hdrMasksOf nv0 exitInfo.live cand.hdr)
          else .inline
        let dupPerEdge :=
          cand.hdr.length + 1 + cand.testExitSize + (if useWrap then 1 else exitInfo.size)
        let extraFull := entryJumps + backJumps - 1
        let growthFull := extraFull * dupPerEdge + (if useWrap then 2 else 0)
        -- Single-latch multi-block or memory/call loop bodies (`backJumps == 1`) with an exit
        -- guard at the bottom latch (`jnz ok (jmp loop) exit`) are bottom-tested latches rather
        -- than early-`continue` diamonds.
        let singleLatchBody :=
          backJumps == 1 && (!contInfo.noGroup || contInfo.hasMemOrCall)
        let fullOk := backJumps ≤ cfg.maxBackJumps &&
          !(cfg.requireTailMajority && !singleLatchBody && 2 * condBack ≥ backJumps) &&
          growthFull ≤ budget
        if fullOk then
          some (mkPlan dir contMasks exitMode contInfo exitInfo contInfo.plan)
        else if condBack < backJumps && ts.length ≤ cfg.maxContLiveVars then
          match peelTFlatHdr cand.hdr dir peelTarget with
          | none => none
          | some contArm =>
            let (contP', expCount, keepCount) := markColdContJumps loopLbl contArm contInfo.plan
            let partialGrowth :=
              (entryJumps + expCount) * dupPerEdge + (if useWrap then 2 else 0)
            if keepCount > 0 && expCount > 0 && expCount ≤ cfg.maxBackJumps &&
                partialGrowth ≤ budget then
              some (mkPlan dir (contMasks ++ [[]]) exitMode contInfo exitInfo contP')
            else none
        else none

/-- Count `.load` steps inside `hdr`. -/
def countHdrLoads : HdrPlan → Nat
  | [] => 0
  | .load _ :: ss => 1 + countHdrLoads ss
  | _ :: ss => countHdrLoads ss

/-- Choose full or partial tail-edge rotation for a single-block `.group (sig := [ts])` given
body `b`, `cand : HdrCand`, and continuation `infoK`. -/
def decideRot {rs : List Ty} (cfg : RotConfig) (ts : List Ty) (nv : Nat) (b : TFlat rs)
    (cand : HdrCand) (infoK : PlanInfo) : Option RotPlan :=
  let opCap := if cand.hdrTests == 0 then cfg.maxHdrOps else cfg.maxJoinHdrOps
  let backs := getJumpCount 0 cand.armT.jumps + getJumpCount 0 cand.armE.jumps
  if cand.hdrTests > cfg.maxHdrTests || cand.hdrOps > opCap then none
  else if cand.hdrTests > 0 && (backs > 1 || countHdrLoads cand.hdr > 1) then none
  else
    match decideRotCore cfg ts nv 0 1 cfg.dupBudget id b cand infoK
        fun dir cMs xm _ ei cP => .groupRot dir cand.hdr cMs xm cP ei.plan infoK.plan with
    | some rp@(.groupRot _ _ cMs _ _ _ _) =>
      if cand.hdrTests > 0 && countTrues cMs > 2 then none else some rp
    | other => other

/-- Choose full or partial join-block rotation for `.group [ts] (.group [tsJoin] joinBlk hdrBody)`
where loop back-edges jump to label `1` and `joinBlk` exits cleanly via `joinMask`. -/
def decideRotJoin {rs : List Ty} (cfg : RotConfig) (ts : List Ty) (nv : Nat)
    (joinMask : List Bool) (joinPlan : RotPlan) (hdrBody : TFlat rs)
    (cand : HdrCand) (infoK : PlanInfo) : Option RotPlan :=
  if cand.hdrTests > cfg.maxJoinHdrTests || cand.hdrOps > cfg.maxJoinHdrOps then none
  else
    decideRotCore cfg ts nv 1 2 cfg.joinDupBudget (fun base => maskOrFor ts base joinMask)
      hdrBody cand infoK fun dir cMs xm _ ei cP =>
        .groupRotJoin dir cand.hdr cMs xm joinMask joinPlan cP ei.plan infoK.plan

/-- True iff `tf` is an immediate jump to the enclosing join block (label `0`). -/
def isJumpZero {rs : List Ty} : TFlat rs → Bool
  | .jump 0 _ => true
  | _ => false

/-- Prepend a header step to each candidate below `opCap` by direct structural recursion. -/
def prependStepCands (st : HdrStep) (opCap : Nat) : List HdrCand → List HdrCand
  | [] => []
  | c :: cs =>
    let rest := prependStepCands st opCap cs
    if c.hdrOps < opCap then { c with hdr := st :: c.hdr, hdrOps := c.hdrOps + 1 } :: rest
    else rest

/-- Chain `.test tdir` onto at most `fuel` candidates below `maxT`, ending with `tail`. -/
def chainTestCands (maxT : Nat) (tdir : Bool) (exJumps : JumpCounts) (exSz : Nat) :
    List HdrCand → Nat → List HdrCand → List HdrCand
  | [], _, tail => tail
  | _, 0, tail => tail
  | c' :: cs, fuel + 1, tail =>
    if c'.hdrTests < maxT then
      { c' with
        hdr := .test tdir :: c'.hdr
        hdrTests := c'.hdrTests + 1
        testExitJumps := mergeJumps exJumps c'.testExitJumps
        testExitSize := exSz + c'.testExitSize } ::
        chainTestCands maxT tdir exJumps exSz cs fuel tail
    else chainTestCands maxT tdir exJumps exSz cs (fuel + 1) tail

mutual
/-- Strictly linear single-pass bottom-up analyzer on `TFlat rs`: computes rotation plans,
liveness, jump counts, straight-line and chained `&&`-header candidates (deepest-header first,
bounded by `maxJoinHdrOps` / `maxHdrTests`), and inner single-block `.group` summaries without
re-traversing subtrees (`match` destructuring keeps call-by-name `whnf` `O(n)` too). -/
def analyzeTFlat (cfg : RotConfig) {rs : List Ty} (nv : Nat) : TFlat rs → PlanInfo
  | .let_ (ts := ts) op k =>
    match analyzeTFlat cfg (nv + ts.length) k with
    | ⟨kp, kr, ksz, kng, kmc, kl, kj, kcj, kcands, _⟩ =>
      let opCap := Nat.max cfg.maxHdrOps cfg.maxJoinHdrOps
      let cands := if isSafeHdrOp op.code then prependStepCands (.let_ ts) opCap kcands else []
      let p := if kr then .letP kp else .leaf
      ⟨p, kr, 1 + ksz, kng, kmc, addIdxArgs nv op.args kl, kj, kcj, cands, none⟩
  | .roAddr _ k | .fnAddr _ k =>
    match analyzeTFlat cfg (nv + 1) k with
    | ⟨kp, kr, ksz, kng, kmc, kl, kj, kcj, _, _⟩ =>
      let p := if kr then .loadP kp else .leaf
      ⟨p, kr, 1 + ksz, kng, kmc, kl, kj, kcj, [], none⟩
  | .load t a k =>
    match analyzeTFlat cfg (nv + 1) k with
    | ⟨kp, kr, ksz, kng, _, kl, kj, kcj, kcands, _⟩ =>
      let opCap := Nat.max cfg.maxHdrOps cfg.maxJoinHdrOps
      let cands := prependStepCands (.load t) opCap kcands
      let p := if kr then .loadP kp else .leaf
      ⟨p, kr, 1 + ksz, kng, true, addIdxArgs nv (ts := [i64]) (a, ()) kl, kj, kcj, cands, none⟩
  | .store v a k =>
    match analyzeTFlat cfg nv k with
    | ⟨kp, kr, ksz, kng, _, kl, kj, kcj, _, _⟩ =>
      let l := addIdxArgs nv (ts := [_, i64]) (v, a, ()) kl
      let p := if kr then .storeP kp else .leaf
      ⟨p, kr, 1 + ksz, kng, true, l, kj, kcj, [], none⟩
  | .call _ (bs := bs) args k _ =>
    match analyzeTFlat cfg (nv + bs.length) k with
    | ⟨kp, kr, ksz, kng, _, kl, kj, kcj, _, _⟩ =>
      let p := if kr then .callP kp else .leaf
      ⟨p, kr, 1 + ksz, kng, true, addIdxArgs nv args kl, kj, kcj, [], none⟩
  | .callTable _ (bs := bs) idx args k =>
    match analyzeTFlat cfg (nv + bs.length) k with
    | ⟨kp, kr, ksz, kng, _, kl, kj, kcj, _, _⟩ =>
      let p := if kr then .callP kp else .leaf
      let l := addIdxArgs nv (ts := [i32]) (idx, ()) (addIdxArgs nv args kl)
      ⟨p, kr, 1 + ksz, kng, true, l, kj, kcj, [], none⟩
  | .callInd fn (bs := bs) args k =>
    match analyzeTFlat cfg (nv + bs.length) k with
    | ⟨kp, kr, ksz, kng, _, kl, kj, kcj, _, _⟩ =>
      let p := if kr then .callP kp else .leaf
      let l := addIdxArgs nv (ts := [i64]) (fn, ()) (addIdxArgs nv args kl)
      ⟨p, kr, 1 + ksz, kng, true, l, kj, kcj, [], none⟩
  | .stackalloc _ _ ts body k =>
    match analyzeTFlat cfg (nv + 1) body, analyzeTFlat cfg (nv + ts.length) k with
    | ⟨bp, br, bsz, bng, _, bl, _, _, _, _⟩,
      ⟨kp, kr, ksz, kng, _, kl, kj, kcj, _, _⟩ =>
      let hr := br || kr
      let p := if hr then .jnzP bp kp else .leaf
      ⟨p, hr, 1 + bsz + ksz, bng && kng, true, trieUnion bl kl, kj, kcj, [], none⟩
  | .jnz c t e =>
    match analyzeTFlat cfg nv t, analyzeTFlat cfg nv e with
    | ⟨tp, tr, tsz, tng, tmc, tl, tj, tcj, tcands, _⟩,
      ⟨ep, er, esz, eng, emc, el, ej, ecj, ecands, _⟩ =>
      let ct := match t with | .jump j _ => [(j, 1)] | _ => tcj
      let ce := match e with | .jump j _ => [(j, 1)] | _ => ecj
      let sC := addIdxArgs nv (ts := [.bool]) (c, ()) .empty
      let l := trieUnion sC (trieUnion tl el)
      let cand : HdrCand := ⟨[], 0, 0, [], 0,
        ⟨tp, tsz, tng, tmc, tl, tj, ct⟩, ⟨ep, esz, eng, emc, el, ej, ce⟩⟩
      let maxT := Nat.max cfg.maxHdrTests cfg.maxJoinHdrTests
      let tailE :=
        if isJumpZero t || (tng && tsz ≤ cfg.maxTestExitSize) then
          chainTestCands maxT false tj tsz ecands 7 [cand]
        else [cand]
      let outCands :=
        if isJumpZero e || (eng && esz ≤ cfg.maxTestExitSize) then
          chainTestCands maxT true ej esz tcands 7 tailE
        else tailE
      let hr := tr || er
      let p := if hr then .jnzP tp ep else .leaf
      ⟨p, hr, 1 + tsz + esz, tng && eng, tmc || emc, l, mergeJumps tj ej, mergeJumps ct ce,
        outCands, none⟩
  | .jump j args =>
    ⟨.leaf, false, 1, true, false, addIdxArgs nv args .empty, [(j, 1)], [], [], none⟩
  | .ret vs =>
    ⟨.leaf, false, 1, true, false, addIdxArgs nv vs .empty, [], [], [], none⟩
  | .exit _ args =>
    ⟨.leaf, false, 1, true, false, addIdxArgs nv args .empty, [], [], [], none⟩
  | .hlt => ⟨.leaf, false, 1, true, false, .empty, [], [], [], none⟩
  | .group (sig := [ts]) (.cons b .nil) k =>
    match analyzeTFlat cfg (nv + ts.length) b, analyzeTFlat cfg nv k with
    | ⟨bp, br, bsz, _, _, bl, bj, bcj, bcands, bjg⟩,
      ki@⟨kp, kr, ksz, _, _, kl, kj, kcj, kcands, _⟩ =>
      let totLive := trieUnion bl kl
      let outJumps := shiftJumps 1 (mergeJumps bj kj)
      let outCond := shiftJumps 1 (mergeJumps bcj kcj)
      let totSize := 1 + bsz + ksz
      let baseRp? := bcands.findSome? fun cand => decideRot cfg ts nv b cand ki
      let rp? := match baseRp? with
        | some rp => some rp
        | none =>
          match b, bjg with
          | .group (sig := [_]) (.cons _ .nil) hdrBody, some jg =>
            if getJumpCount 0 jg.joinJumps == 0 && getJumpCount 1 jg.joinJumps == 0 then
              let joinMask := liveMaskOf nv ts.length jg.joinLive
              jg.hdrCands.findSome? fun cand =>
                decideRotJoin cfg ts nv joinMask jg.joinPlan hdrBody cand ki
            else none
          | _, _ => none
      let jg : JoinGroupInfo := ⟨bp, bl, bj, kcands⟩
      match rp? with
      | some rp => ⟨rp, true, totSize, false, true, totLive, outJumps, outCond, [], some jg⟩
      | none =>
        let hr := br || kr
        let p := if hr then .groupKeep [bp] kp else .leaf
        ⟨p, hr, totSize, false, true, totLive, outJumps, outCond, [], some jg⟩
  | .group (sig := sig) bs k =>
    match analyzeTBlocks cfg nv bs, analyzeTFlat cfg nv k with
    | (bsP, bHasRot, bSz, bLive, bJumps, bCond), ⟨kp, kr, ksz, _, _, kl, kj, kcj, _, _⟩ =>
      let hr := bHasRot || kr
      let p := if hr then .groupKeep bsP kp else .leaf
      ⟨p, hr, 1 + bSz + ksz, false, true, trieUnion bLive kl,
        shiftJumps sig.length (mergeJumps bJumps kj),
        shiftJumps sig.length (mergeJumps bCond kcj), [], none⟩

/-- Block-list companion for `analyzeTFlat`. -/
def analyzeTBlocks (cfg : RotConfig) {rs : List Ty} (nv : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig →
    List RotPlan × Bool × Nat × Trie Unit × JumpCounts × JumpCounts
  | _, .nil => ([], false, 0, .empty, [], [])
  | _, .cons (ts := ts) b bs =>
    match analyzeTFlat cfg (nv + ts.length) b, analyzeTBlocks cfg nv bs with
    | ⟨bp, br, bsz, _, _, bl, bj, bcj, _, _⟩, (ps, hr, sz, l, jc, cj) =>
      (bp :: ps, br || hr, bsz + sz, trieUnion bl l, mergeJumps bj jc, mergeJumps bcj cj)
end

/-- Construct a `RotPlan` directly from a reified `TFlat` body in a single linear pass. -/
def buildRotPlan (cfg : RotConfig := defaultRotConfig) {as rs : List Ty}
    (tf : TFlat rs) : RotPlan :=
  (analyzeTFlat cfg as.length tf).plan

/-- Native `TFlat` CFG loop rotation. -/
def loopRotateFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (cfg : RotConfig := defaultRotConfig) : TFlat rs :=
  let plan := buildRotPlan (as := as) cfg tf
  if plan.hasRot then
    match validateRotPlanFlat plan tf as.length with
    | some _ =>
      let initE := insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))
      rewriteRotWithFlat false plan tf as.length initE 0 .empty as.length 0
    | none => tf
  else tf

/-- `TFlatFn` wrapper for `loopRotateFlat`. -/
def loopRotateFlatFn (f : TFlatFn) (cfg : RotConfig := defaultRotConfig) : TFlatFn :=
  ⟨f.name, f.as, f.rs, loopRotateFlat f.as f.body cfg⟩

end LoopRotate

/-! ## Top-level `Func.loopRotate` and `Fn.loopRotate` entry points -/

open LoopRotate in
/-- Apply verified loop rotation guided by `plan : RotPlan` to a closed function `f`. Returns
`f` unchanged if validation fails. -/
def Func.loopRotateWithPlan {as rs : List Ty} (plan : RotPlan) (f : Func as rs) : Func as rs :=
  let tf := reifyFunc f
  match validateRotPlanFlat plan tf as.length with
  | some _ =>
    let initE := OptFlatPlanKit.insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))
    denoteFunc (rewriteRotWithFlat false plan tf as.length initE 0 .empty as.length 0)
  | none => f

open LoopRotate in
/-- Perform `TFlat`-canonical CFG loop rotation on a closed function. -/
def Func.loopRotate {as rs : List Ty} (f : Func as rs) (cfg : RotConfig := defaultRotConfig) :
    Func as rs :=
  denoteFunc (loopRotateFlat as (reifyFunc f) cfg)

/-- Apply `Func.loopRotate` to a named function, preserving metadata. -/
def Fn.loopRotate (fn : Fn) (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.loopRotate fn.body cfg⟩

end LeanQbe.T
