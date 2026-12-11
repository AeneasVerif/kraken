module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.Flat

/-!
# CFG Loop Rotation Pass (`LeanQbe.T.LoopRotate`)

Transforms single-block `while`-style header-tested loops `.group (sig := [ts]) (.cons b .nil) k`
whose block body `b` begins with a short straight-line header `H` (`let_` / `load` chain) ending in
`.jnz c armT armE` where one arm (`exitArm`) has `0` jumps back to the loop and the other arm
(`contArm`) has `≥ 1` back-edges:

1. **`buildRotPlan`** (Phase 1, untrusted `O(N)` `TFlat` planner): scans `reifyFunc f` bottom-up
   tracking jump counts, subtree sizes, and referenced variable levels, selecting loops that fit
   within header, back-edge, and code-growth caps (`defaultRotConfig`). Projects minimal masks so
   dead header booleans/temporaries add zero extra block parameters on `loop_rot` (and wraps large
   or structured `exitArm`s into an outer 1-block join `.group` `exit_lbl` with minimal live
   parameters).
2. **`validateRotPlan` / `rewriteRot`** (Phase 2, verified PHOAS validator & single-pass rewriter):
   confirms header structure, `exitArm` absence of back-edges (`BoolL`), and liveness masks for
   dropped parameters, then rewrites entries and back-edges to evaluate `H` at each jump target so
   loops become bottom-tested (`jcc loop_rot`).
3. **`Func.loopRotate` / `Fn.loopRotate`**: skips `rewriteRot` immediately if `!plan.hasRot`,
   falling back cleanly if validation ever rejects.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

namespace LoopRotate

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

/-- All-`none` tuple used to inspect a block signature independently of live argument values. -/
def tupAllNone {V : Ty → Type} : (ts : List Ty) → Tup (OptArg V) ts
  | [] => ()
  | _ :: ts => (none, tupAllNone ts)

/-- Materialize `OptArg` variables into `Arg`s, substituting `.imm default` for `none`. -/
def optVarsToArgs {V : Ty → Type} : {ts : List Ty} → Tup (OptArg V) ts → Tup (Arg V) ts
  | [], () => ()
  | _ :: _, (o, os) => (flatOptArg (.var o), optVarsToArgs os)

/-! ## Rewriter label representation -/

/-- Sweep label mapping outer labels (`keep`), rotated loop entries (`expand`), and partial
loop-body targets that may either expand the header (`expand`) or jump back to the shared
header block `lHdr` (`expandOrKeep`). -/
inductive RotL (V : Ty → Type) (L : List Ty → Type) (rs : List Ty) : List Ty → Type
  | keep {ts : List Ty} (l : L ts) : RotL V L rs ts
  | expand {ts : List Ty} (f : Tup (Arg V) ts → Expr V L rs) : RotL V L rs ts
  | expandOrKeep {ts : List Ty} (f : Tup (Arg V) ts → Expr V L rs) (lHdr : L ts) :
      RotL V L rs ts
  | dead {ts : List Ty} : RotL V L rs ts

/-- Wrap outer target labels into `RotL.keep`. -/
def wrapKeepLabels {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Tup L sig → Tup (RotL V L rs) sig
  | [], () => ()
  | _ :: _, (l, ls) => (.keep l, wrapKeepLabels ls)

/-- Build `exitArm`-side labels matching `sig` (`.dead` is unreachable in validated `exitArm`s). -/
def exitLabels {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (ts : List Ty) :
    Tup (RotL V L rs) [ts] :=
  (.dead, ())

/-! ## Phase 2: Verified PHOAS validator (`validateRotPlan`) -/

/-- Add variable keys in a `Tup (Arg K) ts` into a `Trie Unit` set. -/
def addArgsSet {ts : List Ty} (as : Tup (Arg K) ts) (s : Trie Unit) : Trie Unit :=
  addArgKeys as s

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

/-- Validate a `.leaf` subtree (collecting referenced variable levels and rejecting any `false`
jump target). -/
def validateLeaf {rs : List Ty} : Expr K BoolL rs → Nat → Option (Trie Unit)
  | .let_ (ts := ts) op k, nv => do
    let s ← validateLeaf (k (Tup.levels ts nv)) (nv + ts.length)
    pure (addArgsSet op.args s)
  | .roAddr _ k, nv => validateLeaf (k nv) (nv + 1)
  | .load _ a k, nv => do
    let s ← validateLeaf (k nv) (nv + 1)
    pure (addArgKey a s)
  | .store v a k, nv => do
    let s ← validateLeaf k nv
    pure (addArgKey v (addArgKey a s))
  | .call _ (bs := bs) args k _, nv => do
    let s ← validateLeaf (k (Tup.levels bs nv)) (nv + bs.length)
    pure (addArgsSet args s)
  | .callTable _ (bs := bs) idx args k, nv => do
    let s ← validateLeaf (k (Tup.levels bs nv)) (nv + bs.length)
    pure (addArgKey idx (addArgsSet args s))
  | .stackalloc _ _ (ts := ts) body k, nv => do
    let sb ← validateLeaf (body nv true) (nv + 1)
    let sk ← validateLeaf (k (Tup.levels ts nv)) (nv + ts.length)
    pure (trieUnion sb sk)
  | .jnz c t e, nv => do
    let st ← validateLeaf t nv
    let se ← validateLeaf e nv
    pure (addArgKey c (trieUnion st se))
  | .jump lb args, _ => if lb then pure (addArgsSet args .empty) else none
  | .ret vs, _ => pure (addArgsSet vs .empty)
  | .exit _ args, _ => pure (addArgsSet args .empty)
  | .hlt, _ => pure .empty
  | .group (sig := sig) bs k, nv => do
    let ls := trueLabels sig
    let sb ← validateLeafB (bs ls) nv
    let sk ← validateLeaf (k ls) nv
    pure (trieUnion sb sk)
where
  /-- Block-list companion for `validateLeaf`. -/
  validateLeafB {rs : List Ty} :
      {sig : List (List Ty)} → Blocks K BoolL rs sig → Nat → Option (Trie Unit)
    | _, .nil, _ => pure .empty
    | _, .cons (ts := ts) b bs, nv => do
      let s ← validateLeaf (b (Tup.levels ts nv)) (nv + ts.length)
      let ss ← validateLeafB bs nv
      pure (trieUnion s ss)

/-- Validate a header prefix `hdr` ending in `.jnz`, returning `(hdrVars, armT, armE, nvAfter)`
along with an updated variable-level cursor. -/
def validateHdr {rs : List Ty} :
    HdrPlan → Expr K BoolL rs → Nat →
    Option (Trie Unit × Expr K BoolL rs × Expr K BoolL rs × Nat)
  | [], .jnz c t e, nv => pure (addArgKey c .empty, t, e, nv)
  | .let_ dts :: ss, .let_ (ts := dts') op k, nv =>
    match tysDecEq dts dts' with
    | isTrue h =>
      if isSafeHdrOp op.code then do
        let (s, t, e, nv') ← validateHdr ss (k (h ▸ Tup.levels dts nv)) (nv + dts.length)
        pure (addArgsSet op.args s, t, e, nv')
      else none
    | isFalse _ => none
  | .load t :: ss, .load t' a k, nv =>
    match tyDecEq t t' with
    | isTrue h => do
      let (s, te, ee, nv') ← validateHdr ss (k (h ▸ nv)) (nv + 1)
      pure (addArgKey a s, te, ee, nv')
    | isFalse _ => none
  | .test dir :: ss, .jnz c t e, nv => do
    let contArm := if dir then t else e
    let exitArm := if dir then e else t
    let sx ← validateLeaf exitArm nv
    let (s, armT, armE, nv') ← validateHdr ss contArm nv
    pure (addArgKey c (trieUnion sx s), armT, armE, nv')
  | _, _, _ => none

/-- Step down `hdr` along `Expr K BoolL rs` in `O(|hdr|)` to extract `(armT, armE)` without
re-walking intermediate `.test` exit subtrees (`validateHdr` on the `false`-bound loop body
already checks `isSafeHdrOp`, `validateLeaf` on `.test` exit arms, and collects `hdrVars`). -/
def peelHdrK {rs : List Ty} :
    HdrPlan → Expr K BoolL rs → Nat → Option (Expr K BoolL rs × Expr K BoolL rs)
  | [], .jnz _ t e, _ => pure (t, e)
  | .let_ dts :: ss, .let_ (ts := dts') _ k, nv =>
    match tysDecEq dts dts' with
    | isTrue h => peelHdrK ss (k (h ▸ Tup.levels dts nv)) (nv + dts.length)
    | isFalse _ => none
  | .load t :: ss, .load t' _ k, nv =>
    match tyDecEq t t' with
    | isTrue h => peelHdrK ss (k (h ▸ nv)) (nv + 1)
    | isFalse _ => none
  | .test dir :: ss, .jnz _ t e, nv =>
    peelHdrK ss (if dir then t else e) nv
  | _, _, _ => none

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

/-- Parameterized `validateRotPlan` allowing `keepJumpPlan` on `.jump true` edges when
`allowHdr = true` (inside partial-rotation loop bodies). -/
def validateRotPlanWith {rs : List Ty} (allowHdr : Bool) :
    RotPlan → Expr K BoolL rs → Nat → Option (Trie Unit)
  | .leaf, ek, nv => validateLeaf ek nv
  | .letP p, .let_ (ts := ts) op k, nv => do
    let s ← validateRotPlanWith allowHdr p (k (Tup.levels ts nv)) (nv + ts.length)
    pure (addArgsSet op.args s)
  | .loadP p, .roAddr _ k, nv => validateRotPlanWith allowHdr p (k nv) (nv + 1)
  | .loadP p, .load _ a k, nv => do
    let s ← validateRotPlanWith allowHdr p (k nv) (nv + 1)
    pure (addArgKey a s)
  | .storeP p, .store v a k, nv => do
    let s ← validateRotPlanWith allowHdr p k nv
    pure (addArgKey v (addArgKey a s))
  | .callP p, .call _ (bs := bs) args k _, nv => do
    let s ← validateRotPlanWith allowHdr p (k (Tup.levels bs nv)) (nv + bs.length)
    pure (addArgsSet args s)
  | .callP p, .callTable _ (bs := bs) idx args k, nv => do
    let s ← validateRotPlanWith allowHdr p (k (Tup.levels bs nv)) (nv + bs.length)
    pure (addArgKey idx (addArgsSet args s))
  | .jnzP tp ep, .jnz c t e, nv => do
    let st ← validateRotPlanWith allowHdr tp t nv
    let se ← validateRotPlanWith allowHdr ep e nv
    pure (addArgKey c (trieUnion st se))
  | .jnzP .leaf .leaf, .jump lb args, _ =>
    if allowHdr && lb then pure (addArgsSet args .empty) else none
  | .groupKeep bsP kP, .group (sig := sig) bs k, nv => do
    let ls := trueLabels sig
    let sb ← validateKeepB allowHdr bsP (bs ls) nv
    let sk ← validateRotPlanWith allowHdr kP (k ls) nv
    pure (trieUnion sb sk)
  | .groupRot dir hdr contMasks exitMode contP exitP entryP,
    .group (sig := [ts]) bs k, nv => do
    let xsLvls := Tup.levels ts nv
    let nv0 := nv + ts.length
    let (sh, armTF, armEF, _) ← validateHdr hdr ((bs (false, ())).get .here xsLvls) nv0
    let (armT, armE) ← peelHdrK hdr ((bs (true, ())).get .here xsLvls) nv0
    let armCont := if dir then armT else armE
    let armExit := if dir then armEF else armTF
    let isPart := isPartialMasks hdr contMasks
    let sc ← validateRotPlanWith (allowHdr || isPart) contP armCont (nv0 + hdrStepCount hdr)
    let sx ← validateRotPlanWith allowHdr exitP armExit (nv0 + hdrStepCount hdr)
    let se ← validateRotPlanWith allowHdr entryP (k (true, ())) nv
    if !checkDeadStepMasks nv0 sc hdr contMasks then none
    else match exitMode with
    | .inline => pure (trieUnion sh (trieUnion sc (trieUnion sx se)))
    | .wrap xsMask hMasks =>
      if checkDeadMask nv sx ts xsMask && checkDeadStepMasks nv0 sx hdr hMasks then
        pure (trieUnion sh (trieUnion sc (trieUnion sx se)))
      else none
  | .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP,
    .group (sig := [ts]) bs k, nv => do
    let xsLvls := Tup.levels ts nv
    let nv0 := nv + ts.length
    match (bs (true, ())).get .here xsLvls, (bs (false, ())).get .here xsLvls with
    | .group (sig := [tsJoin]) joinBsT hdrBodyT,
      .group (sig := [tsJoin']) joinBsF hdrBodyF =>
      match tysDecEq tsJoin tsJoin' with
      | isFalse _ => none
      | isTrue _ => do
        let _ := joinBsT
        let sj ← validateRotPlanWith allowHdr joinP
          ((joinBsF (false, ())).get .here (Tup.levels tsJoin' nv0)) (nv0 + tsJoin'.length)
        if !checkDeadMask nv sj ts joinMask then none
        else do
          let (sh, armTF, armEF, _) ← validateHdr hdr (hdrBodyF (true, ())) nv0
          let (armT, armE) ← peelHdrK hdr (hdrBodyT (true, ())) nv0
          let armCont := if dir then armT else armE
          let armExit := if dir then armEF else armTF
          let isPart := isPartialMasks hdr contMasks
          let sc ← validateRotPlanWith (allowHdr || isPart) contP armCont
            (nv0 + hdrStepCount hdr)
          let sx ← validateRotPlanWith allowHdr exitP armExit (nv0 + hdrStepCount hdr)
          let se ← validateRotPlanWith allowHdr entryP (k (true, ())) nv
          if !checkDeadStepMasks nv0 sc hdr contMasks then none
          else match exitMode with
          | .inline => pure (trieUnion sh (trieUnion sj (trieUnion sc (trieUnion sx se))))
          | .wrap xsMask hMasks =>
            if checkDeadMask nv sx ts xsMask && checkDeadStepMasks nv0 sx hdr hMasks &&
                maskSubset ts joinMask xsMask then
              pure (trieUnion sh (trieUnion sj (trieUnion sc (trieUnion sx se))))
            else none
    | _, _ => none
  | .jnzP bp kp, .stackalloc _ _ (ts := ts) body k, nv => do
    let sb ← validateRotPlanWith false bp (body nv true) (nv + 1)
    let sk ← validateRotPlanWith allowHdr kp (k (Tup.levels ts nv)) (nv + ts.length)
    pure (trieUnion sb sk)
  | _, _, _ => none
where
  /-- Block-list companion matching `.groupKeep` plans against block bodies. -/
  validateKeepB {rs : List Ty} (allowHdr : Bool) :
      List RotPlan → {sig : List (List Ty)} → Blocks K BoolL rs sig → Nat → Option (Trie Unit)
    | [], _, .nil, _ => pure .empty
    | p :: ps, _, .cons (ts := ts) b bs, nv => do
      let s ← validateRotPlanWith allowHdr p (b (Tup.levels ts nv)) (nv + ts.length)
      let ss ← validateKeepB allowHdr ps bs nv
      pure (trieUnion s ss)
    | _, _, _, _ => none

/-- Check `validateRotPlan` structurally over `p : RotPlan`, returning `some liveVars` on
success or `none` if structure, label permissions, or dead-variable masks fail. -/
def validateRotPlan {rs : List Ty} (plan : RotPlan) (ek : Expr K BoolL rs) (nv : Nat) :
    Option (Trie Unit) :=
  validateRotPlanWith false plan ek nv

/-! ## Phase 2: Verified single-pass PHOAS rewriter (`rewriteRot`) -/

/-- Identity flattening rewriter for `.leaf` subtrees (replacing `OptArg` and `RotL.keep`). -/
def flatExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr (OptArg V) (RotL V L rs) rs → Expr V L rs
  | .let_ op k => .let_ (flatOptOp op) fun xs => flatExpr (k (someVarsToOpt xs))
  | .roAddr sym k => .roAddr sym fun p => flatExpr (k (some (.var p)))
  | .load t a k => .load t (flatOptArg a) fun v => flatExpr (k (some (.var v)))
  | .store v a k => .store (flatOptArg v) (flatOptArg a) (flatExpr k)
  | .call f (hint := h) args k =>
    .call f (hint := h) (flatOptArgs args) fun xs => flatExpr (k (someVarsToOpt xs))
  | .callTable tbl idx args k =>
    .callTable tbl (flatOptArg idx) (flatOptArgs args) fun xs => flatExpr (k (someVarsToOpt xs))
  | .stackalloc size align body k =>
    .stackalloc size align
      (fun p d => flatExpr (body (some (.var p)) (.keep d)))
      (fun xs => flatExpr (k (someVarsToOpt xs)))
  | .jnz c t e => .jnz (flatOptArg c) (flatExpr t) (flatExpr e)
  | .jump (.keep l) args => .jump l (flatOptArgs args)
  | .jump (.expand f) args | .jump (.expandOrKeep f _) args => f (flatOptArgs args)
  | .jump .dead _ => .hlt
  | .ret vs => .ret (flatOptArgs vs)
  | .exit f args => .exit f (flatOptArgs args)
  | .hlt => .hlt
  | .group bs k =>
    .group (fun ls => flatBlocks (bs (wrapKeepLabels ls))) fun ls =>
      flatExpr (k (wrapKeepLabels ls))
where
  /-- Block-list companion for `flatExpr`. -/
  flatBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
      {sig : List (List Ty)} → Blocks (OptArg V) (RotL V L rs) rs sig → Blocks V L rs sig
    | _, .nil => .nil
    | _, .cons b bs => .cons (fun xs => flatExpr (b (someVarsToOpt xs))) (flatBlocks bs)

/-- Emit header `hdr` along `e`, collecting masked continuation and exit tuples via CPS and
terminating with `.jnz` invoking `onCont` and `onExit`. -/
def hdrEmit {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {tailC tailX : List Ty}
    (dir : Bool) (tailCArgs : Tup (Arg V) tailC) (tailXArgs : Tup (Arg V) tailX) :
    (hdr : HdrPlan) → (cMs xMs : List (List Bool)) →
    Expr (OptArg V) (RotL V L rs) rs →
    (Tup (Arg V) (stepMasksSig hdr cMs tailC) → Expr V L rs) →
    (Expr (OptArg V) (RotL V L rs) rs → Tup (Arg V) (stepMasksSig hdr xMs tailX) → Expr V L rs) →
    Expr V L rs
  | [], _, _, .jnz c armT armE, kC, kX =>
    if dir then .jnz (flatOptArg c) (kC tailCArgs) (kX armE tailXArgs)
    else .jnz (flatOptArg c) (kX armT tailXArgs) (kC tailCArgs)
  | .let_ dts :: ss, cMs, xMs, .let_ (ts := dts') op k, kC, kX =>
    match tysDecEq dts dts' with
    | isTrue rfl =>
      .let_ (flatOptOp op) fun ys =>
        hdrEmit dir tailCArgs tailXArgs ss cMs.tail xMs.tail (k (someVarsToOpt ys))
          (fun rest => kC (tupAppend (tupSelectArgs dts (cMs.headD []) (toArgTup ys)) rest))
          (fun ex rest => kX ex (tupAppend (tupSelectArgs dts (xMs.headD []) (toArgTup ys)) rest))
    | isFalse _ => .hlt
  | .load t :: ss, cMs, xMs, .load t' a k, kC, kX =>
    match tyDecEq t t' with
    | isTrue rfl =>
      .load t (flatOptArg a) fun v =>
        let as1 : Tup (Arg V) [t] := (.var v, ())
        hdrEmit dir tailCArgs tailXArgs ss cMs.tail xMs.tail (k (some (.var v)))
          (fun rest => kC (tupAppend (tupSelectArgs [t] (cMs.headD []) as1) rest))
          (fun ex rest => kX ex (tupAppend (tupSelectArgs [t] (xMs.headD []) as1) rest))
    | isFalse _ => .hlt
  | .test tdir :: ss, cMs, xMs, .jnz c armT armE, kC, kX =>
    let kRec (armCont : Expr (OptArg V) (RotL V L rs) rs) :=
      hdrEmit dir tailCArgs tailXArgs ss cMs.tail xMs.tail armCont kC kX
    if tdir then .jnz (flatOptArg c) (kRec armT) (flatExpr armE)
    else .jnz (flatOptArg c) (flatExpr armT) (kRec armE)
  | _, _, _, _, _, _ => .hlt

/-- Peel header steps `hdr` from `e`, passing live block parameters from `params` (`none` for
masked-out slots) to reach either `contArm` (`wantCont = true`) or `exitArm` (`wantCont =
false`). -/
def hdrPeel {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {tail : List Ty}
    (dir wantCont : Bool) :
    (hdr : HdrPlan) → (ms : List (List Bool)) →
    Tup V (stepMasksSig hdr ms tail) →
    Expr (OptArg V) (RotL V L rs) rs →
    Expr (OptArg V) (RotL V L rs) rs
  | [], _, _, .jnz _ armT armE => if wantCont == dir then armT else armE
  | .let_ dts :: ss, ms, params, .let_ (ts := dts') _ k =>
    match tysDecEq dts dts' with
    | isTrue rfl =>
      let (stepLive, rest) := tupSplit (filterTys dts (ms.headD [])) params
      let ys : Tup (OptArg V) dts := tupWiden dts (ms.headD []) stepLive
      hdrPeel dir wantCont ss ms.tail rest (k ys)
    | isFalse _ => .hlt
  | .load t :: ss, ms, params, .load t' _ k =>
    match tyDecEq t t' with
    | isTrue rfl =>
      let (stepLive, rest) := tupSplit (filterTys [t] (ms.headD [])) params
      let y1 : OptArg V t := (tupWiden [t] (ms.headD []) stepLive).1
      hdrPeel dir wantCont ss ms.tail rest (k y1)
    | isFalse _ => .hlt
  | .test tdir :: ss, ms, params, .jnz _ armT armE =>
    hdrPeel dir wantCont ss ms.tail params (if tdir then armT else armE)
  | _, _, _, _ => .hlt

/-- Split trailing `tail` variables from `stepMasksSig hdr ms tail`. -/
def splitTail {V : Ty → Type} {tail : List Ty} :
    (hdr : HdrPlan) → (ms : List (List Bool)) →
    Tup V (stepMasksSig hdr ms tail) → Tup V tail
  | [], _, xs => xs
  | st :: ss, ms, params =>
    let (_, rest) := tupSplit (filterTys st.tys (ms.headD [])) params
    splitTail ss ms.tail rest

/-- Extract the peeled continuation arm inside a rotated loop body block. -/
@[reducible] def rotBodyExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {ts : List Ty}
    (dir : Bool) (hdr : HdrPlan) (contMasks : List (List Bool))
    (bs : Tup (RotL V L rs) [ts] → Blocks (OptArg V) (RotL V L rs) rs [ts])
    (jLbl : RotL V L rs ts) (rotParams : Tup V (rotSig hdr contMasks ts)) :
    Expr (OptArg V) (RotL V L rs) rs :=
  let xs := splitTail hdr contMasks rotParams
  hdrPeel dir true hdr contMasks rotParams ((bs (jLbl, ())).get .here (someVarsToOpt xs))

/-- Unwrap a single-block join-group expression `e`, substituting `joinLbl` for its inner join
label `J_join` (assuming its join signature matches `tsJoin`). -/
@[reducible] def unwrapJoinExpr {V : Ty → Type} {L : List Ty → Type} {rs tsJoin : List Ty}
    (e : Expr (OptArg V) (RotL V L rs) rs) (joinLbl : RotL V L rs tsJoin) :
    Expr (OptArg V) (RotL V L rs) rs :=
  match e with
  | .group (sig := [tsJoin']) _ hdrBody =>
    match tysDecEq tsJoin tsJoin' with
    | isTrue rfl => hdrBody (joinLbl, ())
    | isFalse _ => .hlt
  | _ => .hlt

/-- Unwrap a single-block join-group loop body `(bs (jLoop, ())).get .here xs`, substituting
`joinLbl` for its inner join label `J_join` (assuming its join signature matches `tsJoin`). -/
@[reducible] def unwrapJoinBody {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {ts tsJoin : List Ty}
    (bs : Tup (RotL V L rs) [ts] → Blocks (OptArg V) (RotL V L rs) rs [ts])
    (jLoop : RotL V L rs ts) (xs : Tup (OptArg V) ts)
    (joinLbl : RotL V L rs tsJoin) : Expr (OptArg V) (RotL V L rs) rs :=
  unwrapJoinExpr ((bs (jLoop, ())).get .here xs) joinLbl

/-- Rewrite a validated PHOAS expression structurally following `p : RotPlan`, optionally allowing
`keepJumpPlan` jumps to `lHdr` when `allowHdr = true`. -/
def rewriteRotWith {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Bool → RotPlan → Expr (OptArg V) (RotL V L rs) rs → Expr V L rs
  | _, .leaf, e => flatExpr e
  | allowHdr, .letP p, .let_ op k =>
    .let_ (flatOptOp op) fun xs => rewriteRotWith allowHdr p (k (someVarsToOpt xs))
  | allowHdr, .loadP p, .roAddr sym k =>
    .roAddr sym fun v => rewriteRotWith allowHdr p (k (some (.var v)))
  | allowHdr, .loadP p, .load t a k =>
    .load t (flatOptArg a) fun v => rewriteRotWith allowHdr p (k (some (.var v)))
  | allowHdr, .storeP p, .store v a k =>
    .store (flatOptArg v) (flatOptArg a) (rewriteRotWith allowHdr p k)
  | allowHdr, .callP p, .call f (hint := h) args k =>
    .call f (hint := h) (flatOptArgs args) fun xs =>
      rewriteRotWith allowHdr p (k (someVarsToOpt xs))
  | allowHdr, .callP p, .callTable tbl idx args k =>
    .callTable tbl (flatOptArg idx) (flatOptArgs args) fun xs =>
      rewriteRotWith allowHdr p (k (someVarsToOpt xs))
  | allowHdr, .jnzP tp ep, .jnz c t e =>
    .jnz (flatOptArg c) (rewriteRotWith allowHdr tp t) (rewriteRotWith allowHdr ep e)
  | true, .jnzP .leaf .leaf, .jump j args =>
    match j with
    | .expandOrKeep _ lHdr => .jump lHdr (flatOptArgs args)
    | .expand f => f (flatOptArgs args)
    | .keep l => .jump l (flatOptArgs args)
    | .dead => .hlt
  | allowHdr, .groupKeep bsP kP, .group bs k =>
    .group (fun ls => rewriteKeepB allowHdr bsP (bs (wrapKeepLabels ls)))
      fun ls => rewriteRotWith allowHdr kP (k (wrapKeepLabels ls))
  | allowHdr, .groupRot dir hdr contMasks exitMode contP exitP entryP,
    .group (sig := [ts]) bs k =>
    let bFun := fun xs => (bs (exitLabels ts)).get .here xs
    let emitLoop (mkHdrCont : L (rotSig hdr contMasks ts) → Tup (Arg V) ts → Expr V L rs) :
        Expr V L rs :=
      if isPartialMasks hdr contMasks then
        .group (sig := [rotSig hdr contMasks ts, ts])
          (fun (J_rot, J_hdr, ()) =>
            .cons (fun rotParams =>
              rewriteRotWith true contP
                (rotBodyExpr dir hdr contMasks bs (.expandOrKeep (mkHdrCont J_rot) J_hdr)
                  rotParams))
              (.cons (fun hdrParams => mkHdrCont J_rot (toArgTup hdrParams)) .nil))
          (fun (J_rot, _, ()) =>
            rewriteRotWith allowHdr entryP (k (.expand (mkHdrCont J_rot), ())))
      else
        .group (sig := [rotSig hdr contMasks ts])
          (fun (J_rot, ()) =>
            .cons (fun rotParams =>
              rewriteRotWith allowHdr contP
                (rotBodyExpr dir hdr contMasks bs (.expand (mkHdrCont J_rot)) rotParams))
              .nil)
          (fun (J_rot, ()) =>
            rewriteRotWith allowHdr entryP (k (.expand (mkHdrCont J_rot), ())))
    match exitMode with
    | .inline =>
      let onExit := fun exitExpr (_ : Tup (Arg V) (stepMasksSig hdr [] ts)) =>
        rewriteRotWith allowHdr exitP exitExpr
      emitLoop fun J_rot args =>
        hdrEmit (tailC := ts) (tailX := ts) dir args args hdr contMasks []
          (bFun (someArgsToOpt args)) (fun rotArgs => .jump J_rot rotArgs) onExit
    | .wrap xsMask hMasks =>
      let exitBlock := fun (exitParams : Tup V (exitSig hdr hMasks xsMask ts)) =>
        let xsTail := splitTail hdr hMasks exitParams
        let xsOpt := tupWiden ts xsMask xsTail
        let arm := hdrPeel dir false hdr hMasks exitParams (bFun xsOpt)
        rewriteRotWith allowHdr exitP arm
      .group (sig := [exitSig hdr hMasks xsMask ts])
        (fun _ => .cons exitBlock .nil)
        (fun (J_exit, ()) =>
          emitLoop fun J_rot args =>
            hdrEmit (tailC := ts) (tailX := filterTys ts xsMask)
              dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks
              (bFun (someArgsToOpt args)) (fun rotArgs => .jump J_rot rotArgs)
              (fun _ exitArgs => .jump J_exit exitArgs))
  | allowHdr, .groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP,
    .group (sig := [ts]) bs k =>
    match (bs (.dead, ())).get .here (tupAllNone ts) with
    | .group (sig := [tsJoin]) _ _ =>
      .group (sig := [filterTys ts joinMask ++ tsJoin])
        (fun _ =>
          .cons (fun joinParams =>
            let (xsLive, joinVars) := tupSplit (filterTys ts joinMask) joinParams
            let xsOpt := tupWiden ts joinMask xsLive
            match (bs (.dead, ())).get .here xsOpt with
            | .group (sig := [tsJoin']) joinBs _ =>
              match tysDecEq tsJoin tsJoin' with
              | isTrue rfl =>
                rewriteRotWith allowHdr joinP
                  ((joinBs (.dead, ())).get .here (someVarsToOpt joinVars))
              | isFalse _ => .hlt
            | _ => .hlt) .nil)
        (fun (J_join, ()) =>
          let mkJoinLbl (args : Tup (Arg V) ts) : RotL V L rs tsJoin :=
            .expand fun joinArgs =>
              .jump J_join (tupAppend (tupSelectArgs ts joinMask args) joinArgs)
          let emitLoop (mkHdrCont : L (rotSig hdr contMasks ts) → Tup (Arg V) ts → Expr V L rs) :
              Expr V L rs :=
            if isPartialMasks hdr contMasks then
              .group (sig := [rotSig hdr contMasks ts, ts])
                (fun (J_rot, J_hdr, ()) =>
                  .cons (fun rotParams =>
                    let xs := splitTail hdr contMasks rotParams
                    let bBody := unwrapJoinBody bs (.expandOrKeep (mkHdrCont J_rot) J_hdr)
                      (someVarsToOpt xs) (mkJoinLbl (toArgTup xs))
                    rewriteRotWith true contP (hdrPeel dir true hdr contMasks rotParams bBody))
                    (.cons (fun hdrParams => mkHdrCont J_rot (toArgTup hdrParams)) .nil))
                (fun (J_rot, _, ()) =>
                  rewriteRotWith allowHdr entryP (k (.expand (mkHdrCont J_rot), ())))
            else
              .group (sig := [rotSig hdr contMasks ts])
                (fun (J_rot, ()) =>
                  .cons (fun rotParams =>
                    let xs := splitTail hdr contMasks rotParams
                    let bBody := unwrapJoinBody bs (.expand (mkHdrCont J_rot))
                      (someVarsToOpt xs) (mkJoinLbl (toArgTup xs))
                    rewriteRotWith allowHdr contP (hdrPeel dir true hdr contMasks rotParams bBody))
                    .nil)
                (fun (J_rot, ()) =>
                  rewriteRotWith allowHdr entryP (k (.expand (mkHdrCont J_rot), ())))
          match exitMode with
          | .inline =>
            let onExit := fun exitExpr (_ : Tup (Arg V) (stepMasksSig hdr [] ts)) =>
              rewriteRotWith allowHdr exitP exitExpr
            emitLoop fun J_rot args =>
              let bBody := unwrapJoinBody bs .dead (someArgsToOpt args) (mkJoinLbl args)
              hdrEmit (tailC := ts) (tailX := ts) dir args args hdr contMasks []
                bBody (fun rotArgs => .jump J_rot rotArgs) onExit
          | .wrap xsMask hMasks =>
            let exitBlock := fun (exitParams : Tup V (exitSig hdr hMasks xsMask ts)) =>
              let xsTail := splitTail hdr hMasks exitParams
              let xsOpt := tupWiden ts xsMask xsTail
              let xsDummy := optVarsToArgs xsOpt
              let bBody := unwrapJoinBody bs .dead xsOpt (mkJoinLbl xsDummy)
              rewriteRotWith allowHdr exitP (hdrPeel dir false hdr hMasks exitParams bBody)
            .group (sig := [exitSig hdr hMasks xsMask ts])
              (fun _ => .cons exitBlock .nil)
              (fun (J_exit, ()) =>
                emitLoop fun J_rot args =>
                  let bBody := unwrapJoinBody bs .dead (someArgsToOpt args) (mkJoinLbl args)
                  hdrEmit (tailC := ts) (tailX := filterTys ts xsMask)
                    dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks
                    bBody (fun rotArgs => .jump J_rot rotArgs)
                    (fun _ exitArgs => .jump J_exit exitArgs)))
    | _ => .hlt
  | allowHdr, .jnzP bp kp, .stackalloc size align body k =>
    .stackalloc size align
      (fun p d => rewriteRotWith false bp (body (some (.var p)) (.keep d)))
      (fun xs => rewriteRotWith allowHdr kp (k (someVarsToOpt xs)))
  | _, _, _ => .hlt
where
  /-- Block-list companion for `.groupKeep`. -/
  rewriteKeepB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (allowHdr : Bool) :
      List RotPlan → {sig : List (List Ty)} → Blocks (OptArg V) (RotL V L rs) rs sig →
      Blocks V L rs sig
    | [], _, bs => flatExpr.flatBlocks bs
    | p :: ps, _, .cons b bs =>
      .cons (fun xs => rewriteRotWith allowHdr p (b (someVarsToOpt xs)))
        (rewriteKeepB allowHdr ps bs)
    | _ :: _, _, .nil => .nil

/-- Rewrite a validated PHOAS expression structurally following `p : RotPlan`. -/
def rewriteRot {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (plan : RotPlan) (e : Expr (OptArg V) (RotL V L rs) rs) : Expr V L rs :=
  rewriteRotWith false plan e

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
def hasBackJump (tgt : Nat) : {rs : List Ty} → TFlat rs → Bool
  | _, .let_ _ k | _, .roAddr _ k | _, .load _ _ k | _, .store _ _ k | _, .call _ _ _ k _
  | _, .callTable _ _ _ _ k | _, .stackalloc _ _ _ _ k =>
    hasBackJump tgt k
  | _, .jnz _ t e => hasBackJump tgt t || hasBackJump tgt e
  | _, .jump j _ => j == tgt
  | _, .ret _ | _, .exit _ _ | _, .hlt => false
  | _, .group (sig := sig) bs k =>
    hasBackJumpB (tgt + sig.length) bs || hasBackJump (tgt + sig.length) k

/-- Block-list companion for `hasBackJump`. -/
def hasBackJumpB (tgt : Nat) : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, _, .nil => false
  | _, _, .cons b bs => hasBackJump tgt b || hasBackJumpB tgt bs
end

mutual
/-- Count `.jump` occurrences targeting label `tgt` inside `tf`. -/
def countBackJumps (tgt : Nat) : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ _ k | _, .roAddr _ k | _, .load _ _ k | _, .store _ _ k | _, .call _ _ _ k _
  | _, .callTable _ _ _ _ k | _, .stackalloc _ _ _ _ k =>
    countBackJumps tgt k
  | _, .jnz _ t e => countBackJumps tgt t + countBackJumps tgt e
  | _, .jump j _ => if j == tgt then 1 else 0
  | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group (sig := sig) bs k =>
    countBackJumpsB (tgt + sig.length) bs + countBackJumps (tgt + sig.length) k

/-- Block-list companion for `countBackJumps`. -/
def countBackJumpsB (tgt : Nat) : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, _, .nil => 0
  | _, _, .cons b bs => countBackJumps tgt b + countBackJumpsB tgt bs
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
  | .roAddr _ k, p | .load _ _ k, p =>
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
  | .callTable _ _ _ _ k, p =>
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
  | .roAddr _ k =>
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

end LoopRotate

/-! ## Top-level `Func.loopRotate` and `Fn.loopRotate` entry points -/

open LoopRotate in
/-- Apply verified loop rotation guided by `plan : RotPlan` to a closed function `f`. Returns
`f` unchanged if validation fails. -/
def Func.loopRotateWithPlan {as rs : List Ty} (plan : RotPlan) (f : Func as rs) : Func as rs :=
  match validateRotPlan plan (f K BoolL (Tup.levels as 0)) as.length with
  | some _ => fun V L xs => rewriteRot plan (f (OptArg V) (RotL V L rs) (someVarsToOpt xs))
  | none => f

open LoopRotate in
/-- Perform single-pass `TFlat`-planned, PHOAS-verified CFG loop rotation on a closed function. -/
def Func.loopRotate {as rs : List Ty} (f : Func as rs) (cfg : RotConfig := defaultRotConfig) :
    Func as rs :=
  let tf := reifyFunc f
  let plan := buildRotPlan (as := as) cfg tf
  if plan.hasRot then Func.loopRotateWithPlan plan (denoteFunc tf) else denoteFunc tf

/-- Apply `Func.loopRotate` to a named function, preserving metadata. -/
def Fn.loopRotate (fn : Fn) (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.loopRotate fn.body cfg⟩

end LeanQbe.T
