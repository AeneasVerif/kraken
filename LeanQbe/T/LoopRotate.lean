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
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T

namespace LoopRotate

open OptFlatPlanKit

attribute [local instance] Val.inhabited

/-- Type-erased label predicate marking outer labels (`true`) vs forbidden loop target (`false`). -/
abbrev BoolL : List Ty → Type := fun _ => Bool

/-- Build an all-`true` tuple of `BoolL` predicates matching `sig`. -/
def trueLabels (sig : List (List Ty)) : Tup BoolL sig :=
  List.casesOn (motive := fun s => Tup BoolL s) sig () fun _ sig' => (true, trueLabels sig')
termination_by structural sig

/-- Kernel-friendly decidable equality on `List Ty` built on `tyDecEq`. -/
def tysDecEq (a b : List Ty) : Decidable (a = b) :=
  List.casesOn (motive := fun x => Decidable (x = b)) a
    (List.casesOn (motive := fun y => Decidable ([] = y)) b
      (isTrue rfl) (fun _ _ => isFalse (fun h => by cases h)))
    (fun x xs =>
      List.casesOn (motive := fun y => Decidable (x :: xs = y)) b
        (isFalse (fun h => by cases h))
        (fun y ys =>
          match tyDecEq x y with
          | isTrue ha =>
            match tysDecEq xs ys with
            | isTrue hbs => isTrue (ha ▸ hbs ▸ rfl)
            | isFalse h => isFalse (fun e => by cases e; exact h rfl)
          | isFalse h => isFalse (fun e => by cases e; exact h rfl)))
termination_by structural a

/-! ## Loop rotation plan and heuristic configuration -/

/-- One straight-line operation in a duplicated loop header. -/
inductive HdrStep : Type
  | let_ (dts : List Ty)
  | load (t : Ty)
  | test (dir : Bool)

/-- Parameter types bound by one header step. -/
@[reducible] def HdrStep.tys (s : HdrStep) : List Ty :=
  HdrStep.casesOn s (fun dts => dts) (fun t => [t]) (fun _ => [])

/-- Straight-line loop header prefix prior to `.jnz`. -/
abbrev HdrPlan : Type := List HdrStep

/-- Count non-branch header steps (`let_` and `load`) in `hdr`. -/
def HdrPlan.hdrOps (hdr : HdrPlan) : Nat :=
  List.casesOn hdr 0 fun s ss =>
    HdrStep.casesOn s (fun _ => 1 + HdrPlan.hdrOps ss) (fun _ => 1 + HdrPlan.hdrOps ss)
      (fun _ => HdrPlan.hdrOps ss)
termination_by structural hdr

/-- Count chained `.test` branches in `hdr`. -/
def HdrPlan.hdrTests (hdr : HdrPlan) : Nat :=
  List.casesOn hdr 0 fun s ss =>
    HdrStep.casesOn s (fun _ => HdrPlan.hdrTests ss) (fun _ => HdrPlan.hdrTests ss)
      (fun _ => 1 + HdrPlan.hdrTests ss)
termination_by structural hdr

set_option genCtorIdx true in
/-- How the non-looping exit arm of a rotated loop is emitted. -/
inductive ExitMode : Type
  | inline
  | wrap (xsMask : List Bool) (hMasks : List (List Bool))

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

mutual
/-- True iff `p` performs at least one loop rotation. -/
def RotPlan.hasRot (p : RotPlan) : Bool :=
  RotPlan.casesOn p false
    (fun k => k.hasRot) (fun k => k.hasRot) (fun k => k.hasRot) (fun k => k.hasRot)
    (fun t e => t.hasRot || e.hasRot)
    (fun bs k => RotPlan.listHasRot bs || k.hasRot)
    (fun _ _ _ _ _ _ _ => true)
    (fun _ _ _ _ _ _ _ _ _ => true)
termination_by structural p

/-- True iff any plan in `bs` performs a loop rotation. -/
def RotPlan.listHasRot (ps : List RotPlan) : Bool :=
  List.casesOn ps false fun p rest => p.hasRot || RotPlan.listHasRot rest
termination_by structural ps
end

/-- True iff `code` is pure, total, and non-trapping, so duplicating it in a rotated loop header
cannot introduce traps or floating-point nondeterminism. -/
def isSafeHdrOp {as rs : List Ty} (code : OpCode as rs) : Bool :=
  let nf : Ty → Bool := fun t => !t.hasFloat
  let nfI : Ty → BitVec 8 → Bool := fun t _ => !t.hasFloat
  let tN : Nat → Bool := fun _ => true
  let fN : Nat → Bool := fun _ => false
  let fT : Ty → Bool := fun _ => false
  let tT2 : Ty → Ty → Bool := fun _ _ => true
  let fT2 : Ty → Ty → Bool := fun _ _ => false
  let shuf : Ty → Bool := fun t => !t.hasFloat && t.size != 0 && t.size % 128 == 0
  let shufI : Ty → BitVec 8 → Bool := fun t _ => shuf t
  let fT2N : Ty → Ty → Nat → Bool := fun _ _ _ => false
  let fFN : Fmt → Nat → Bool := fun _ _ => false
  let fNF : Nat → Fmt → Bool := fun _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    nf nf nf nf nf nf nf nf nf nfI
    nf nf nf nf nf tN tN (fun t => t.bswapOk) tN tN
    tN tN tN (fun _ t _ _ => !t.hasFloat) nf (fun t _ _ => !t.hasFloat)
    (fun m n => Nat.ble m n) (fun m n => Nat.ble m n) (fun m n => Nat.ble n m) tN
    tN tN tN tN fN fN fN fN fN fN
    fN fN tT2 tT2 (fun t u _ => !t.hasFloat && !u.hasFloat) shufI shuf shufI shufI true
    true true (fun _ _ => false) fT fT2 fT2N fT2N (fun _ _ => false) fT2 fT
    fT fT fT fT fT fT fT (fun _ _ _ _ => false) fFN fFN
    fNF fNF (fun _ _ => false) fT2 (fun _ => false) fT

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
def tupAppend {f : Ty → Type} {as bs : List Ty} : Tup f as → Tup f bs → Tup f (as ++ bs) :=
  List.casesOn (motive := fun s => Tup f s → Tup f bs → Tup f (s ++ bs)) as
    (fun _ ys => ys)
    (fun _ _ xs ys => (xs.1, tupAppend xs.2 ys))
termination_by structural as

/-- Split a concatenated heterogeneous tuple at prefix `as`. -/
def tupSplit {f : Ty → Type} (as : List Ty) {bs : List Ty} :
    Tup f (as ++ bs) → Tup f as × Tup f bs :=
  List.casesOn (motive := fun s => Tup f (s ++ bs) → Tup f s × Tup f bs) as
    (fun ys => ((), ys))
    (fun _ as' rest =>
      let r := tupSplit as' rest.2
      ((rest.1, r.1), r.2))
termination_by structural as

/-- Optional operand binder enabling dead header/exit variables to be bound as `none`. -/
abbrev OptArg (V : Ty → Type) (t : Ty) : Type := Option (Arg V t)

/-- Flatten `Arg (OptArg V) t` into `Arg V t`, substituting `default` for dead `none` slots. -/
def flatOptArg {V : Ty → Type} {t : Ty} (a : Arg (OptArg V) t) : Arg V t :=
  Arg.casesOn a (fun o => Option.casesOn o (.imm default) fun x => x) Arg.imm

/-- Map `flatOptArg` across an operand tuple. -/
abbrev flatOptArgs {V : Ty → Type} {ts : List Ty} :
    Tup (Arg (OptArg V)) ts → Tup (Arg V) ts :=
  tupMapArg fun _ => flatOptArg

/-- Flatten operands of an `Op (OptArg V) rs` into `Op V rs`. -/
def flatOptOp {V : Ty → Type} {rs : List Ty} (op : Op (OptArg V) rs) : Op V rs :=
  ⟨op.code, flatOptArgs op.args⟩

/-- Lift concrete operands `Tup (Arg V) ts` into all-`some` `OptArg` binders. -/
def someArgsToOpt {V : Ty → Type} {ts : List Ty} : Tup (Arg V) ts → Tup (OptArg V) ts :=
  List.casesOn (motive := fun s => Tup (Arg V) s → Tup (OptArg V) s) ts
    (fun _ => ()) (fun _ _ xs => (some xs.1, someArgsToOpt xs.2))
termination_by structural ts

/-- Lift concrete variables `Tup V ts` into all-`some` `OptArg` binders. -/
def someVarsToOpt {V : Ty → Type} {ts : List Ty} : Tup V ts → Tup (OptArg V) ts :=
  List.casesOn (motive := fun s => Tup V s → Tup (OptArg V) s) ts
    (fun _ => ()) (fun _ _ xs => (some (.var xs.1), someVarsToOpt xs.2))
termination_by structural ts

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
def maskOrFor (ts : List Ty) (as bs : List Bool) : List Bool :=
  List.casesOn ts [] fun _ ts' => (as.headD true || bs.headD true) :: maskOrFor ts' as.tail bs.tail
termination_by structural ts

/-- True iff every position of `ts` kept by `sub` is also kept by `sup` (missing entries default
to `true`). -/
def maskSubset (ts : List Ty) (sub sup : List Bool) : Bool :=
  List.casesOn ts true fun _ ts' =>
    (!(sub.headD true) || sup.headD true) && maskSubset ts' sub.tail sup.tail
termination_by structural ts

/-- Materialize `OptArg` variables into `Arg`s, substituting `.imm default` for `none`. -/
def optVarsToArgs {V : Ty → Type} {ts : List Ty} : Tup (OptArg V) ts → Tup (Arg V) ts :=
  List.casesOn (motive := fun s => Tup (OptArg V) s → Tup (Arg V) s) ts
    (fun _ => ()) (fun _ _ xs => (flatOptArg (.var xs.1), optVarsToArgs xs.2))
termination_by structural ts

/-- Split trailing `tail` variables from `stepMasksSig hdr ms tail`. -/
def splitTail {V : Ty → Type} {tail : List Ty} (hdr : HdrPlan) (ms : List (List Bool)) :
    Tup V (stepMasksSig hdr ms tail) → Tup V tail :=
  List.casesOn (motive := fun h => Tup V (stepMasksSig h ms tail) → Tup V tail) hdr
    (fun xs => xs)
    (fun st ss params =>
      let r := tupSplit (filterTys st.tys (ms.headD [])) params
      splitTail ss ms.tail r.2)
termination_by structural hdr

/-! ## Phase 2: Verified `TFlat` validator & zero-shift rewriter -/

/-- Check that every masked-out variable position `[lvl .. lvl + ts.length)` is absent from `s`. -/
def checkDeadMask (lvl : Nat) (s : Trie Unit) : (ts : List Ty) → List Bool → Bool
  | [], _ => true
  | _ :: ts, bs =>
    (bs.headD true || !(s.find? lvl).isSome) && checkDeadMask (lvl + 1) s ts bs.tail

/-- Check dead masks across every step of `hdr : HdrPlan` starting at level `lvl`. -/
def checkDeadStepMasks (lvl : Nat) (s : Trie Unit) (hdr : HdrPlan) (ms : List (List Bool)) : Bool :=
  List.casesOn hdr true fun st ss =>
    checkDeadMask lvl s st.tys (ms.headD []) &&
      checkDeadStepMasks (lvl + st.tys.length) s ss ms.tail
termination_by structural hdr

/-- Total parameter count bound by a header plan. -/
def hdrStepCount (hdr : HdrPlan) : Nat :=
  List.casesOn hdr 0 fun s ss => s.tys.length + hdrStepCount ss
termination_by structural hdr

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
def wrapKeepLabelsFlat {rs : List Ty} {sig : List (List Ty)} :
    Tup KL sig → Tup (RotLFlat rs) sig :=
  List.casesOn (motive := fun s => Tup KL s → Tup (RotLFlat rs) s) sig
    (fun _ => ()) (fun _ _ xs => (.keep xs.1, wrapKeepLabelsFlat xs.2))
termination_by structural sig

set_option backward.match.sparseCases true in
mutual
/-- Validate a `.leaf` `TFlat` subtree (collecting live variable levels and rejecting `false`
jump targets). -/
def validateLeafFlat {rs : List Ty} (tf : TFlat rs)
    (nv inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts)) : Option (Trie Unit) :=
  TFlat.casesOn (motive_1 := fun _ => Option (Trie Unit)) tf
    (fun {ts} op k =>
      Option.bind (validateLeafFlat k (nv + ts.length) inLD inLE) fun s =>
        some (addArgKeys (levelArgs nv op.args) s))
    (fun _ k => validateLeafFlat k (nv + 1) inLD inLE)
    (fun _ k => validateLeafFlat k (nv + 1) inLD inLE)
    (fun _ a k =>
      Option.bind (validateLeafFlat k (nv + 1) inLD inLE) fun s =>
        some (addArgKey (levelArg nv a) s))
    (fun v a k =>
      Option.bind (validateLeafFlat k nv inLD inLE) fun s =>
        some (addArgKey (levelArg nv v) (addArgKey (levelArg nv a) s)))
    (fun _ _ bs args k _ =>
      Option.bind (validateLeafFlat k (nv + bs.length) inLD inLE) fun s =>
        some (addArgKeys (levelArgs nv args) s))
    (fun _ _ bs idx args k =>
      Option.bind (validateLeafFlat k (nv + bs.length) inLD inLE) fun s =>
        some (addArgKey (levelArg nv idx) (addArgKeys (levelArgs nv args) s)))
    (fun fn _ bs args k =>
      Option.bind (validateLeafFlat k (nv + bs.length) inLD inLE) fun s =>
        some (addArgKey (levelArg nv fn) (addArgKeys (levelArgs nv args) s)))
    (fun _ _ ts body k =>
      Option.bind (validateLeafFlat body (nv + 1) 1 (Trie.empty.insert 0 ⟨ts, true⟩)) fun sb =>
        Option.bind (validateLeafFlat k (nv + ts.length) inLD inLE) fun sk =>
          some (trieUnion sb sk))
    (fun c t e =>
      Option.bind (validateLeafFlat t nv inLD inLE) fun st =>
        Option.bind (validateLeafFlat e nv inLD inLE) fun se =>
          some (addArgKey (levelArg nv c) (trieUnion st se)))
    (fun {ts} j args =>
      match resolveLabel inLD inLE ts j with
      | some true => pure (addArgKeys (levelArgs nv args) .empty)
      | _ => none)
    (fun vs => pure (addArgKeys (levelArgs nv vs) .empty))
    (fun _ _ args => pure (addArgKeys (levelArgs nv args) .empty))
    (pure .empty)
    (fun {sig} bs k =>
      let inLD' := inLD + sig.length
      let inLE' := insertTupEnv inLD inLE (trueLabels sig)
      Option.bind (validateLeafBFlat bs nv inLD' inLE') fun sb =>
        Option.bind (validateLeafFlat k nv inLD' inLE') fun sk =>
          pure (trieUnion sb sk))
termination_by structural tf

/-- Block-list companion of `validateLeafFlat`. -/
def validateLeafBFlat {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
    (nv inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts)) : Option (Trie Unit) :=
  TBlocks.casesOn (motive_2 := fun _ _ => Option (Trie Unit)) tb (pure .empty)
    fun {ts} {_} b bs =>
      Option.bind (validateLeafFlat b (nv + ts.length) inLD inLE) fun s =>
        Option.bind (validateLeafBFlat bs nv inLD inLE) fun ss =>
          pure (trieUnion s ss)
termination_by structural tb
end

/-- Validate a header prefix `hdr` ending in `.jnz` directly on `TFlat`, returning
`(hdrVars, armT, armE, nvAfter)`. -/
def validateHdrFlat {rs : List Ty} (hdr : HdrPlan) (tf : TFlat rs)
    (nv inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts)) :
    Option (Trie Unit × TFlat rs × TFlat rs × Nat) :=
  let R := Option (Trie Unit × TFlat rs × TFlat rs × Nat)
  let nl : ∀ {ts : List Ty}, Op K ts → TFlat rs → R := fun _ _ => none
  let ns : Sym → TFlat rs → R := fun _ _ => none
  let nld : Ty → Arg K i64 → TFlat rs → R := fun _ _ _ => none
  let nst : ∀ {t : Ty}, Arg K t → Arg K i64 → TFlat rs → R := fun _ _ _ => none
  let nc : Sym → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → InlineHint → R :=
    fun _ _ _ _ _ _ => none
  let nct : CallTable → ∀ {as : List Ty}, List Ty → Arg K i32 → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ _ => none
  let nci : Arg K i64 → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ => none
  let nsa : Nat → Nat → List Ty → TFlat rs → TFlat rs → R := fun _ _ _ _ _ => none
  let njz : Arg K .bool → TFlat rs → TFlat rs → R := fun _ _ _ => none
  let njp : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → R := fun _ _ => none
  let nrt : Tup (Arg K) rs → R := fun _ => none
  let nex : Sym → ∀ {as : List Ty}, Tup (Arg K) as → R := fun _ _ _ => none
  let ngr : ∀ {sig : List (List Ty)}, TBlocks rs sig → TFlat rs → R := fun _ _ => none
  List.casesOn hdr
    (TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci nsa
      (fun c t e => some (addArgKey (levelArg nv c) .empty, t, e, nv))
      njp nrt nex none ngr)
    (fun st ss =>
      HdrStep.casesOn st
        (fun dts =>
          TFlat.casesOn (motive_1 := fun _ => R) tf
            (fun {dts'} op k =>
              match tysDecEq dts dts' with
              | isTrue _ =>
                if isSafeHdrOp op.code then
                  Option.bind (validateHdrFlat ss k (nv + dts.length) inLD inLE) fun r =>
                    some (addArgKeys (levelArgs nv op.args) r.1, r.2.1, r.2.2.1, r.2.2.2)
                else none
              | isFalse _ => none)
            ns ns nld nst nc nct nci nsa njz njp nrt nex none ngr)
        (fun t =>
          TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns
            (fun t' a k =>
              match tyDecEq t t' with
              | isTrue _ =>
                Option.bind (validateHdrFlat ss k (nv + 1) inLD inLE) fun r =>
                  some (addArgKey (levelArg nv a) r.1, r.2.1, r.2.2.1, r.2.2.2)
              | isFalse _ => none)
            nst nc nct nci nsa njz njp nrt nex none ngr)
        (fun tdir =>
          TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci nsa
            (fun c t e =>
              let contArm := if tdir then t else e
              let exitArm := if tdir then e else t
              Option.bind (validateLeafFlat exitArm nv inLD inLE) fun sx =>
                Option.bind (validateHdrFlat ss contArm nv inLD inLE) fun r =>
                  some (addArgKey (levelArg nv c) (trieUnion sx r.1), r.2.1, r.2.2.1, r.2.2.2))
            njp nrt nex none ngr))
termination_by structural hdr

/-- Match a single-block `.group [tsJoin] (.cons joinBody .nil) hdrBody` in `TFlat`. -/
def asSingleJoinGroup {rs : List Ty} (tf : TFlat rs) :
    Option (List Ty × TFlat rs × TFlat rs) :=
  let R := Option (List Ty × TFlat rs × TFlat rs)
  TFlat.casesOn (motive_1 := fun _ => R) tf
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none
    (fun {jSig} joinBs hdrBody =>
      List.casesOn (motive := fun s => TBlocks rs s → R) jSig (fun _ => none)
        (fun tsJoin jSig' =>
          List.casesOn (motive := fun s => TBlocks rs (tsJoin :: s) → R) jSig'
            (fun jb =>
              TBlocks.casesOn (motive_2 := fun _ _ => R) jb none fun joinBody jb' =>
                TBlocks.casesOn (motive_2 := fun _ _ => R) jb'
                  (some ⟨tsJoin, joinBody, hdrBody⟩) (fun _ _ => none))
            (fun _ _ _ => none))
        joinBs)

set_option backward.match.sparseCases true in
/-- Validate a `RotPlan` structurally on `TFlat` (structurally recursive on `RotPlan`). -/
def validateRotPlanWithFlat {rs : List Ty} (allowHdr : Bool) (plan : RotPlan) (tf : TFlat rs)
    (nv inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts)) : Option (Trie Unit) :=
  let R := Option (Trie Unit)
  let nl : ∀ {ts : List Ty}, Op K ts → TFlat rs → R := fun _ _ => none
  let ns : Sym → TFlat rs → R := fun _ _ => none
  let nld : Ty → Arg K i64 → TFlat rs → R := fun _ _ _ => none
  let nst : ∀ {t : Ty}, Arg K t → Arg K i64 → TFlat rs → R := fun _ _ _ => none
  let nc : Sym → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → InlineHint → R :=
    fun _ _ _ _ _ _ => none
  let nct : CallTable → ∀ {as : List Ty}, List Ty → Arg K i32 → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ _ => none
  let nci : Arg K i64 → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ => none
  let nsa : Nat → Nat → List Ty → TFlat rs → TFlat rs → R := fun _ _ _ _ _ => none
  let njz : Arg K .bool → TFlat rs → TFlat rs → R := fun _ _ _ => none
  let njp : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → R := fun _ _ => none
  let nrt : Tup (Arg K) rs → R := fun _ => none
  let nex : Sym → ∀ {as : List Ty}, Tup (Arg K) as → R := fun _ _ _ => none
  let ngr : ∀ {sig : List (List Ty)}, TBlocks rs sig → TFlat rs → R := fun _ _ => none
  RotPlan.casesOn plan
    (validateLeafFlat tf nv inLD inLE)
    (fun p =>
      TFlat.casesOn (motive_1 := fun _ => R) tf
        (fun {ts} op k =>
          Option.bind (validateRotPlanWithFlat allowHdr p k (nv + ts.length) inLD inLE) fun s =>
            some (addArgKeys (levelArgs nv op.args) s))
        ns ns nld nst nc nct nci nsa njz njp nrt nex none ngr)
    (fun p =>
      TFlat.casesOn (motive_1 := fun _ => R) tf nl
        (fun _ k => validateRotPlanWithFlat allowHdr p k (nv + 1) inLD inLE)
        (fun _ k => validateRotPlanWithFlat allowHdr p k (nv + 1) inLD inLE)
        (fun _ a k =>
          Option.bind (validateRotPlanWithFlat allowHdr p k (nv + 1) inLD inLE) fun s =>
            some (addArgKey (levelArg nv a) s))
        nst nc nct nci nsa njz njp nrt nex none ngr)
    (fun p =>
      TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld
        (fun v a k =>
          Option.bind (validateRotPlanWithFlat allowHdr p k nv inLD inLE) fun s =>
            some (addArgKey (levelArg nv v) (addArgKey (levelArg nv a) s)))
        nc nct nci nsa njz njp nrt nex none ngr)
    (fun p =>
      TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst
        (fun _ _ bs args k _ =>
          Option.bind (validateRotPlanWithFlat allowHdr p k (nv + bs.length) inLD inLE) fun s =>
            some (addArgKeys (levelArgs nv args) s))
        (fun _ _ bs idx args k =>
          Option.bind (validateRotPlanWithFlat allowHdr p k (nv + bs.length) inLD inLE) fun s =>
            some (addArgKey (levelArg nv idx) (addArgKeys (levelArgs nv args) s)))
        (fun fn _ bs args k =>
          Option.bind (validateRotPlanWithFlat allowHdr p k (nv + bs.length) inLD inLE) fun s =>
            some (addArgKey (levelArg nv fn) (addArgKeys (levelArgs nv args) s)))
        nsa njz njp nrt nex none ngr)
    (fun tp ep =>
      TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci
        (fun _ _ ts body k =>
          Option.bind
            (validateRotPlanWithFlat false tp body (nv + 1) 1 (Trie.empty.insert 0 ⟨ts, true⟩))
            fun sb =>
              Option.bind (validateRotPlanWithFlat allowHdr ep k (nv + ts.length) inLD inLE)
                fun sk => some (trieUnion sb sk))
        (fun c t e =>
          Option.bind (validateRotPlanWithFlat allowHdr tp t nv inLD inLE) fun st =>
            Option.bind (validateRotPlanWithFlat allowHdr ep e nv inLD inLE) fun se =>
              some (addArgKey (levelArg nv c) (trieUnion st se)))
        (fun {ts} j args =>
          let d1 : RotPlan → R := fun _ => none
          let d2 : RotPlan → RotPlan → R := fun _ _ => none
          let d7 : Bool → HdrPlan → List (List Bool) → ExitMode →
              RotPlan → RotPlan → RotPlan → R := fun _ _ _ _ _ _ _ => none
          let d9 : Bool → HdrPlan → List (List Bool) → ExitMode → List Bool →
              RotPlan → RotPlan → RotPlan → RotPlan → R := fun _ _ _ _ _ _ _ _ _ => none
          RotPlan.casesOn tp
            (RotPlan.casesOn ep
              (Bool.casesOn allowHdr none
                (match resolveLabel inLD inLE ts j with
                | some true => pure (addArgKeys (levelArgs nv args) .empty)
                | _ => none))
              d1 d1 d1 d1 d2 (fun _ _ => none) d7 d9)
            d1 d1 d1 d1 d2 (fun _ _ => none) d7 d9)
        nrt nex none ngr)
    (fun bsP kP =>
      TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci nsa njz njp nrt nex none
        (fun {sig} bs k =>
          let inLD' := inLD + sig.length
          let inLE' := insertTupEnv inLD inLE (trueLabels sig)
          Option.bind (validateKeepBFlat allowHdr bsP bs nv inLD' inLE') fun sb =>
            Option.bind (validateRotPlanWithFlat allowHdr kP k nv inLD' inLE') fun sk =>
              pure (trieUnion sb sk)))
    (fun dir hdr contMasks exitMode contP exitP entryP =>
      TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci nsa njz njp nrt nex none
        (fun bs k =>
          TBlocks.casesOn (motive_2 := fun _ _ => R) bs none fun {ts} {_} b bs' =>
            TBlocks.casesOn (motive_2 := fun _ _ => R) bs'
              (let nv0 := nv + ts.length
               let inLD' := inLD + 1
               let inLE_T := inLE.insert inLD ⟨ts, true⟩
               let inLE_F := inLE.insert inLD ⟨ts, false⟩
               Option.bind (validateHdrFlat hdr b nv0 inLD' inLE_F) fun rh =>
                 let sh := rh.1
                 let armTF := rh.2.1
                 let armEF := rh.2.2.1
                 let armCont := if dir then armTF else armEF
                 let armExit := if dir then armEF else armTF
                 let isPart := isPartialMasks hdr contMasks
                 Option.bind
                   (validateRotPlanWithFlat (allowHdr || isPart) contP armCont
                     (nv0 + hdrStepCount hdr) inLD' inLE_T) fun sc =>
                   Option.bind
                     (validateRotPlanWithFlat allowHdr exitP armExit
                       (nv0 + hdrStepCount hdr) inLD' inLE_F) fun sx =>
                     Option.bind
                       (validateRotPlanWithFlat allowHdr entryP k nv inLD' inLE_T) fun se =>
                       if !checkDeadStepMasks nv0 sc hdr contMasks then none
                       else ExitMode.casesOn exitMode
                         (pure (trieUnion sh (trieUnion sc (trieUnion sx se))))
                         (fun xsMask hMasks =>
                           if checkDeadMask nv sx ts xsMask &&
                               checkDeadStepMasks nv0 sx hdr hMasks then
                             pure (trieUnion sh (trieUnion sc (trieUnion sx se)))
                           else none))
              (fun _ _ => none)))
    (fun dir hdr contMasks exitMode joinMask joinP contP exitP entryP =>
      TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci nsa njz njp nrt nex none
        (fun bs k =>
          TBlocks.casesOn (motive_2 := fun _ _ => R) bs none fun {ts} {_} b bs' =>
            TBlocks.casesOn (motive_2 := fun _ _ => R) bs'
              (Option.casesOn (asSingleJoinGroup b) none fun jg =>
                let tsJoin := jg.1
                let joinBody := jg.2.1
                let hdrBody := jg.2.2
                let nv0 := nv + ts.length
                let inLD_j := inLD + 1
                let inLD_b := inLD + 2
                let inLE_T := inLE.insert inLD ⟨ts, true⟩
                let inLE_F := inLE.insert inLD ⟨ts, false⟩
                let inLE_JT := inLE_T.insert inLD_j ⟨tsJoin, true⟩
                let inLE_JF := inLE_F.insert inLD_j ⟨tsJoin, true⟩
                let inLE_DF := inLE_F.insert inLD_j ⟨tsJoin, false⟩
                Option.bind
                  (validateRotPlanWithFlat allowHdr joinP joinBody
                    (nv0 + tsJoin.length) inLD_b inLE_DF) fun sj =>
                  if !checkDeadMask nv sj ts joinMask then none
                  else Option.bind (validateHdrFlat hdr hdrBody nv0 inLD_b inLE_JF) fun rh =>
                    let sh := rh.1
                    let armTF := rh.2.1
                    let armEF := rh.2.2.1
                    let armCont := if dir then armTF else armEF
                    let armExit := if dir then armEF else armTF
                    let isPart := isPartialMasks hdr contMasks
                    Option.bind
                      (validateRotPlanWithFlat (allowHdr || isPart) contP armCont
                        (nv0 + hdrStepCount hdr) inLD_b inLE_JT) fun sc =>
                      Option.bind
                        (validateRotPlanWithFlat allowHdr exitP armExit
                          (nv0 + hdrStepCount hdr) inLD_b inLE_JF) fun sx =>
                        Option.bind
                          (validateRotPlanWithFlat allowHdr entryP k nv inLD_j inLE_T) fun se =>
                          if !checkDeadStepMasks nv0 sc hdr contMasks then none
                          else ExitMode.casesOn exitMode
                            (pure (trieUnion sh (trieUnion sj (trieUnion sc (trieUnion sx se)))))
                            (fun xsMask hMasks =>
                              if checkDeadMask nv sx ts xsMask &&
                                  checkDeadStepMasks nv0 sx hdr hMasks &&
                                  maskSubset ts joinMask xsMask then
                                pure (trieUnion sh
                                  (trieUnion sj (trieUnion sc (trieUnion sx se))))
                              else none))
              (fun _ _ => none)))
termination_by structural plan
where
  /-- Block-list companion of `validateRotPlanWithFlat`. -/
  validateKeepBFlat {rs : List Ty} (allowHdr : Bool) (ps : List RotPlan)
      {sig : List (List Ty)} (tb : TBlocks rs sig)
      (nv inLD : Nat) (inLE : Trie ((ts : List Ty) × BoolL ts)) : Option (Trie Unit) :=
    List.casesOn ps
      (TBlocks.casesOn (motive_2 := fun _ _ => Option (Trie Unit)) tb (some .empty)
        fun _ _ => none)
      (fun p ps' =>
        TBlocks.casesOn (motive_2 := fun _ _ => Option (Trie Unit)) tb none
          fun {ts} {_} b bs =>
            Option.bind (validateRotPlanWithFlat allowHdr p b (nv + ts.length) inLD inLE) fun s =>
              Option.bind (validateKeepBFlat allowHdr ps' bs nv inLD inLE) fun ss =>
                pure (trieUnion s ss))
  termination_by structural ps

/-- Check `plan : RotPlan` structurally against `tf : TFlat rs` at parameter depth `nv`. -/
def validateRotPlanFlat {rs : List Ty} (plan : RotPlan) (tf : TFlat rs) (nv : Nat) :
    Option (Trie Unit) :=
  validateRotPlanWithFlat false plan tf nv 0 .empty

mutual
/-- Native `TFlat` identity flattening rewriter for `.leaf` subtrees. -/
def flatExprFlat {rs : List Ty} (tf : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × OptArg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × RotLFlat rs ts))
    (outVD outLD : Nat) : TFlat rs :=
  let mapA {t : Ty} (a : Arg K t) : Arg K t := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))
  let mapAs {ts : List Ty} (xs : Tup (Arg K) ts) : Tup (Arg K) ts :=
    idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE xs))
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k =>
      let xs := Tup.levels ts outVD
      .let_ ⟨op.code, mapAs op.args⟩
        (flatExprFlat k (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
          inLD inLE (outVD + ts.length) outLD))
    (fun sym k =>
      .roAddr sym
        (flatExprFlat k (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
          inLD inLE (outVD + 1) outLD))
    (fun sym k =>
      .fnAddr sym
        (flatExprFlat k (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
          inLD inLE (outVD + 1) outLD))
    (fun t a k =>
      .load t (mapA a)
        (flatExprFlat k (inVD + 1) (inVE.insert inVD ⟨t, some (.var outVD)⟩)
          inLD inLE (outVD + 1) outLD))
    (fun v a k =>
      .store (mapA v) (mapA a) (flatExprFlat k inVD inVE inLD inLE outVD outLD))
    (fun f _ bs args k h =>
      let xs := Tup.levels bs outVD
      .call f bs (hint := h) (mapAs args)
        (flatExprFlat k (inVD + bs.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
          inLD inLE (outVD + bs.length) outLD))
    (fun tbl _ bs idx args k =>
      let xs := Tup.levels bs outVD
      .callTable tbl bs (mapA idx) (mapAs args)
        (flatExprFlat k (inVD + bs.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
          inLD inLE (outVD + bs.length) outLD))
    (fun fn _ bs args k =>
      let xs := Tup.levels bs outVD
      .callInd (mapA fn) bs (mapAs args)
        (flatExprFlat k (inVD + bs.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
          inLD inLE (outVD + bs.length) outLD))
    (fun size align ts body k =>
      let xs := Tup.levels ts outVD
      .stackalloc size align ts
        (flatExprFlat body (inVD + 1) (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
          1 (Trie.empty.insert 0 ⟨ts, .keep 0⟩) (outVD + 1) 1)
        (flatExprFlat k (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
          inLD inLE (outVD + ts.length) outLD))
    (fun c t e =>
      .jnz (mapA c)
        (flatExprFlat t inVD inVE inLD inLE outVD outLD)
        (flatExprFlat e inVD inVE inLD inLE outVD outLD))
    (fun {ts} j args =>
      let args' := flatOptArgs (resolveEnvArgs inVD inVE args)
      Option.casesOn (resolveLabel inLD inLE ts j) .hlt fun rl =>
        RotLFlat.casesOn (motive := fun _ => TFlat rs) rl
          (fun l => .jump (idxLabel outLD l) (idxArgs outVD args'))
          (fun f => f outVD outLD args')
          (fun f _ => f outVD outLD args')
          .hlt)
    (fun vs => .ret (mapAs vs))
    (fun f _ args => .exit f (mapAs args))
    .hlt
    (fun {sig} bs k =>
      let wrapped := wrapKeepLabelsFlat (rs := rs) (Tup.levels sig outLD)
      let inLD' := inLD + sig.length
      let inLE' := insertTupEnv inLD inLE wrapped
      let outLD' := outLD + sig.length
      .group
        (flatBlocksFlat bs inVD inVE inLD' inLE' outVD outLD')
        (flatExprFlat k inVD inVE inLD' inLE' outVD outLD'))
termination_by structural tf

/-- Block-list companion of `flatExprFlat`. -/
def flatBlocksFlat {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
    (inVD : Nat) (inVE : Trie ((t : Ty) × OptArg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × RotLFlat rs ts))
    (outVD outLD : Nat) : TBlocks rs sig :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs s) tb .nil fun {ts} {_} b bs =>
    let xs := Tup.levels ts outVD
    .cons
      (flatExprFlat b (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
        inLD inLE (outVD + ts.length) outLD)
      (flatBlocksFlat bs inVD inVE inLD inLE outVD outLD)
termination_by structural tb
end

/-- Peel header steps `hdr` on `TFlat`, binding live block parameters (`none` for masked-out slots)
to reach either `contArm` (`wantCont = true`) or `exitArm` (`wantCont = false`). -/
def hdrPeelFlat {rs tail : List Ty} (dir wantCont : Bool)
    (hdr : HdrPlan) (ms : List (List Bool)) :
    Tup K (stepMasksSig hdr ms tail) →
    TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) →
    Option (TFlat rs × Nat × Trie ((t : Ty) × OptArg K t)) :=
  let R := Option (TFlat rs × Nat × Trie ((t : Ty) × OptArg K t))
  let nl : ∀ {ts : List Ty}, Op K ts → TFlat rs → R := fun _ _ => none
  let ns : Sym → TFlat rs → R := fun _ _ => none
  let nld : Ty → Arg K i64 → TFlat rs → R := fun _ _ _ => none
  let nst : ∀ {t : Ty}, Arg K t → Arg K i64 → TFlat rs → R := fun _ _ _ => none
  let nc : Sym → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → InlineHint → R :=
    fun _ _ _ _ _ _ => none
  let nct : CallTable → ∀ {as : List Ty}, List Ty → Arg K i32 → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ _ => none
  let nci : Arg K i64 → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ => none
  let nsa : Nat → Nat → List Ty → TFlat rs → TFlat rs → R := fun _ _ _ _ _ => none
  let njz : Arg K .bool → TFlat rs → TFlat rs → R := fun _ _ _ => none
  let njp : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → R := fun _ _ => none
  let nrt : Tup (Arg K) rs → R := fun _ => none
  let nex : Sym → ∀ {as : List Ty}, Tup (Arg K) as → R := fun _ _ _ => none
  let ngr : ∀ {sig : List (List Ty)}, TBlocks rs sig → TFlat rs → R := fun _ _ => none
  List.casesOn
    (motive := fun h => Tup K (stepMasksSig h ms tail) → TFlat rs → Nat →
      Trie ((t : Ty) × OptArg K t) → R) hdr
    (fun _ tf inVD inVE =>
      TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci nsa
        (fun _ armT armE => some (if wantCont == dir then armT else armE, inVD, inVE))
        njp nrt nex none ngr)
    (fun st ss =>
      HdrStep.casesOn
        (motive := fun s => Tup K (stepMasksSig (s :: ss) ms tail) → TFlat rs → Nat →
          Trie ((t : Ty) × OptArg K t) → R) st
        (fun dts params tf inVD inVE =>
          TFlat.casesOn (motive_1 := fun _ => R) tf
            (fun {dts'} _ k =>
              match tysDecEq dts dts' with
              | isTrue rfl =>
                let r := tupSplit (filterTys dts (ms.headD [])) params
                let ys : Tup (OptArg K) dts := tupWiden dts (ms.headD []) r.1
                hdrPeelFlat dir wantCont ss ms.tail r.2 k (inVD + dts.length)
                  (insertTupEnv inVD inVE ys)
              | isFalse _ => none)
            ns ns nld nst nc nct nci nsa njz njp nrt nex none ngr)
        (fun t params tf inVD inVE =>
          TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns
            (fun t' _ k =>
              match tyDecEq t t' with
              | isTrue rfl =>
                let r := tupSplit (filterTys [t] (ms.headD [])) params
                let y1 : OptArg K t := (tupWiden [t] (ms.headD []) r.1).1
                hdrPeelFlat dir wantCont ss ms.tail r.2 k (inVD + 1) (inVE.insert inVD ⟨t, y1⟩)
              | isFalse _ => none)
            nst nc nct nci nsa njz njp nrt nex none ngr)
        (fun tdir params tf inVD inVE =>
          TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci nsa
            (fun _ armT armE =>
              hdrPeelFlat dir wantCont ss ms.tail params (if tdir then armT else armE) inVD inVE)
            njp nrt nex none ngr))
termination_by structural hdr

/-- Emit header `hdr` directly on `TFlat`, collecting masked continuation and exit tuples via CPS
and terminating with `.jnz` invoking `kC` and `kX`. -/
def hdrEmitFlat {rs tailC tailX : List Ty}
    (dir : Bool) (tailCArgs : Tup (Arg K) tailC) (tailXArgs : Tup (Arg K) tailX)
    (hdr : HdrPlan) (cMs xMs : List (List Bool)) :
    TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) →
    Nat → Trie ((ts : List Ty) × RotLFlat rs ts) → Nat → Nat →
    (Nat → Tup (Arg K) (stepMasksSig hdr cMs tailC) → TFlat rs) →
    (TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) → Nat →
      Tup (Arg K) (stepMasksSig hdr xMs tailX) → TFlat rs) →
    TFlat rs :=
  let R := TFlat rs
  let hl : ∀ {ts : List Ty}, Op K ts → TFlat rs → R := fun _ _ => .hlt
  let hs : Sym → TFlat rs → R := fun _ _ => .hlt
  let hld : Ty → Arg K i64 → TFlat rs → R := fun _ _ _ => .hlt
  let hst : ∀ {t : Ty}, Arg K t → Arg K i64 → TFlat rs → R := fun _ _ _ => .hlt
  let hc : Sym → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → InlineHint → R :=
    fun _ _ _ _ _ _ => .hlt
  let hct : CallTable → ∀ {as : List Ty}, List Ty → Arg K i32 → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ _ => .hlt
  let hci : Arg K i64 → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ => .hlt
  let hsa : Nat → Nat → List Ty → TFlat rs → TFlat rs → R := fun _ _ _ _ _ => .hlt
  let hjz : Arg K .bool → TFlat rs → TFlat rs → R := fun _ _ _ => .hlt
  let hjp : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → R := fun _ _ => .hlt
  let hrt : Tup (Arg K) rs → R := fun _ => .hlt
  let hex : Sym → ∀ {as : List Ty}, Tup (Arg K) as → R := fun _ _ _ => .hlt
  let hgr : ∀ {sig : List (List Ty)}, TBlocks rs sig → TFlat rs → R := fun _ _ => .hlt
  List.casesOn
    (motive := fun h => TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) →
      Nat → Trie ((ts : List Ty) × RotLFlat rs ts) → Nat → Nat →
      (Nat → Tup (Arg K) (stepMasksSig h cMs tailC) → R) →
      (TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) → Nat →
        Tup (Arg K) (stepMasksSig h xMs tailX) → R) → R) hdr
    (fun tf inVD inVE _ _ outVD _ kC kX =>
      TFlat.casesOn (motive_1 := fun _ => R) tf hl hs hs hld hst hc hct hci hsa
        (fun c armT armE =>
          let c' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE c))
          if dir then .jnz c' (kC outVD tailCArgs) (kX armE inVD inVE outVD tailXArgs)
          else .jnz c' (kX armT inVD inVE outVD tailXArgs) (kC outVD tailCArgs))
        hjp hrt hex .hlt hgr)
    (fun st ss =>
      HdrStep.casesOn
        (motive := fun s => TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) →
          Nat → Trie ((ts : List Ty) × RotLFlat rs ts) → Nat → Nat →
          (Nat → Tup (Arg K) (stepMasksSig (s :: ss) cMs tailC) → R) →
          (TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) → Nat →
            Tup (Arg K) (stepMasksSig (s :: ss) xMs tailX) → R) → R) st
        (fun dts tf inVD inVE inLD inLE outVD outLD kC kX =>
          TFlat.casesOn (motive_1 := fun _ => R) tf
            (fun {dts'} op k =>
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
              | isFalse _ => .hlt)
            hs hs hld hst hc hct hci hsa hjz hjp hrt hex .hlt hgr)
        (fun t tf inVD inVE inLD inLE outVD outLD kC kX =>
          TFlat.casesOn (motive_1 := fun _ => R) tf hl hs hs
            (fun t' a k =>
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
              | isFalse _ => .hlt)
            hst hc hct hci hsa hjz hjp hrt hex .hlt hgr)
        (fun tdir tf inVD inVE inLD inLE outVD outLD kC kX =>
          TFlat.casesOn (motive_1 := fun _ => R) tf hl hs hs hld hst hc hct hci hsa
            (fun c armT armE =>
              let c' := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE c))
              let kRec (armCont : TFlat rs) :=
                hdrEmitFlat dir tailCArgs tailXArgs ss cMs.tail xMs.tail armCont
                  inVD inVE inLD inLE outVD outLD kC kX
              if tdir then
                .jnz c' (kRec armT) (flatExprFlat armE inVD inVE inLD inLE outVD outLD)
              else .jnz c' (flatExprFlat armT inVD inVE inLD inLE outVD outLD) (kRec armE))
            hjp hrt hex .hlt hgr))
termination_by structural hdr

set_option backward.match.sparseCases true in
/-- Rewrite a validated `TFlat` expression structurally following `plan : RotPlan` with zero AST
shifts (structurally recursive on `RotPlan`). -/
def rewriteRotWithFlat {rs : List Ty} (allowHdr : Bool) (plan : RotPlan) (tf : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × OptArg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × RotLFlat rs ts))
    (outVD outLD : Nat) : TFlat rs :=
  let R := TFlat rs
  let hl : ∀ {ts : List Ty}, Op K ts → TFlat rs → R := fun _ _ => .hlt
  let hs : Sym → TFlat rs → R := fun _ _ => .hlt
  let hld : Ty → Arg K i64 → TFlat rs → R := fun _ _ _ => .hlt
  let hst : ∀ {t : Ty}, Arg K t → Arg K i64 → TFlat rs → R := fun _ _ _ => .hlt
  let hc : Sym → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → InlineHint → R :=
    fun _ _ _ _ _ _ => .hlt
  let hct : CallTable → ∀ {as : List Ty}, List Ty → Arg K i32 → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ _ => .hlt
  let hci : Arg K i64 → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ => .hlt
  let hsa : Nat → Nat → List Ty → TFlat rs → TFlat rs → R := fun _ _ _ _ _ => .hlt
  let hjz : Arg K .bool → TFlat rs → TFlat rs → R := fun _ _ _ => .hlt
  let hjp : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → R := fun _ _ => .hlt
  let hrt : Tup (Arg K) rs → R := fun _ => .hlt
  let hex : Sym → ∀ {as : List Ty}, Tup (Arg K) as → R := fun _ _ _ => .hlt
  let hgr : ∀ {sig : List (List Ty)}, TBlocks rs sig → TFlat rs → R := fun _ _ => .hlt
  let mapA {t : Ty} (a : Arg K t) : Arg K t := idxArg outVD (flatOptArg (resolveEnvArg inVD inVE a))
  let mapAs {ts : List Ty} (xs : Tup (Arg K) ts) : Tup (Arg K) ts :=
    idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE xs))
  RotPlan.casesOn plan
    (flatExprFlat tf inVD inVE inLD inLE outVD outLD)
    (fun p =>
      TFlat.casesOn (motive_1 := fun _ => R) tf
        (fun {ts} op k =>
          let xs := Tup.levels ts outVD
          .let_ ⟨op.code, mapAs op.args⟩
            (rewriteRotWithFlat allowHdr p k (inVD + ts.length)
              (insertTupEnv inVD inVE (someVarsToOpt xs)) inLD inLE (outVD + ts.length) outLD))
        hs hs hld hst hc hct hci hsa hjz hjp hrt hex .hlt hgr)
    (fun p =>
      let go1 (t : Ty) (k : TFlat rs) : TFlat rs :=
        rewriteRotWithFlat allowHdr p k (inVD + 1) (inVE.insert inVD ⟨t, some (.var outVD)⟩)
          inLD inLE (outVD + 1) outLD
      TFlat.casesOn (motive_1 := fun _ => R) tf hl
        (fun sym k => .roAddr sym (go1 i64 k))
        (fun sym k => .fnAddr sym (go1 i64 k))
        (fun t a k => .load t (mapA a) (go1 t k))
        hst hc hct hci hsa hjz hjp hrt hex .hlt hgr)
    (fun p =>
      TFlat.casesOn (motive_1 := fun _ => R) tf hl hs hs hld
        (fun v a k =>
          .store (mapA v) (mapA a)
            (rewriteRotWithFlat allowHdr p k inVD inVE inLD inLE outVD outLD))
        hc hct hci hsa hjz hjp hrt hex .hlt hgr)
    (fun p =>
      let goBs (bs : List Ty) (k : TFlat rs) : TFlat rs :=
        let xs := Tup.levels bs outVD
        rewriteRotWithFlat allowHdr p k (inVD + bs.length)
          (insertTupEnv inVD inVE (someVarsToOpt xs)) inLD inLE (outVD + bs.length) outLD
      TFlat.casesOn (motive_1 := fun _ => R) tf hl hs hs hld hst
        (fun f _ bs args k h => .call f bs (hint := h) (mapAs args) (goBs bs k))
        (fun tbl _ bs idx args k => .callTable tbl bs (mapA idx) (mapAs args) (goBs bs k))
        (fun fn _ bs args k => .callInd (mapA fn) bs (mapAs args) (goBs bs k))
        hsa hjz hjp hrt hex .hlt hgr)
    (fun tp ep =>
      TFlat.casesOn (motive_1 := fun _ => R) tf hl hs hs hld hst hc hct hci
        (fun size align ts body k =>
          let xs := Tup.levels ts outVD
          .stackalloc size align ts
            (rewriteRotWithFlat false tp body (inVD + 1)
              (inVE.insert inVD ⟨i64, some (.var outVD)⟩)
              1 (Trie.empty.insert 0 ⟨ts, .keep 0⟩) (outVD + 1) 1)
            (rewriteRotWithFlat allowHdr ep k (inVD + ts.length)
              (insertTupEnv inVD inVE (someVarsToOpt xs)) inLD inLE (outVD + ts.length) outLD))
        (fun c t e =>
          .jnz (mapA c)
            (rewriteRotWithFlat allowHdr tp t inVD inVE inLD inLE outVD outLD)
            (rewriteRotWithFlat allowHdr ep e inVD inVE inLD inLE outVD outLD))
        (fun {ts} j args =>
          let d1 : RotPlan → R := fun _ => .hlt
          let d2 : RotPlan → RotPlan → R := fun _ _ => .hlt
          let d7 : Bool → HdrPlan → List (List Bool) → ExitMode →
              RotPlan → RotPlan → RotPlan → R := fun _ _ _ _ _ _ _ => .hlt
          let d9 : Bool → HdrPlan → List (List Bool) → ExitMode → List Bool →
              RotPlan → RotPlan → RotPlan → RotPlan → R := fun _ _ _ _ _ _ _ _ _ => .hlt
          RotPlan.casesOn tp
            (RotPlan.casesOn ep
              (Bool.casesOn allowHdr .hlt
                (let args' := idxArgs outVD (flatOptArgs (resolveEnvArgs inVD inVE args))
                 match resolveLabel inLD inLE ts j with
                 | some (.expandOrKeep _ lHdr) => .jump (idxLabel outLD lHdr) args'
                 | some (.expand f) => f outVD outLD (flatOptArgs (resolveEnvArgs inVD inVE args))
                 | some (.keep l) => .jump (idxLabel outLD l) args'
                 | some .dead | none => .hlt))
              d1 d1 d1 d1 d2 (fun _ _ => .hlt) d7 d9)
            d1 d1 d1 d1 d2 (fun _ _ => .hlt) d7 d9)
        hrt hex .hlt hgr)
    (fun bsP kP =>
      TFlat.casesOn (motive_1 := fun _ => R) tf hl hs hs hld hst hc hct hci hsa hjz hjp hrt hex .hlt
        (fun {sig} bs k =>
          let wrapped := wrapKeepLabelsFlat (rs := rs) (Tup.levels sig outLD)
          let inLD' := inLD + sig.length
          let inLE' := insertTupEnv inLD inLE wrapped
          let outLD' := outLD + sig.length
          .group
            (rewriteKeepBFlat allowHdr bsP bs inVD inVE inLD' inLE' outVD outLD')
            (rewriteRotWithFlat allowHdr kP k inVD inVE inLD' inLE' outVD outLD')))
    (fun dir hdr contMasks exitMode contP exitP entryP =>
      TFlat.casesOn (motive_1 := fun _ => R) tf hl hs hs hld hst hc hct hci hsa hjz hjp hrt hex .hlt
        (fun bs k =>
          TBlocks.casesOn (motive_2 := fun _ _ => R) bs .hlt fun {ts} {_} b bs' =>
            TBlocks.casesOn (motive_2 := fun _ _ => R) bs'
              (let inLD_b := inLD + 1
               let inLE_dead := inLE.insert inLD ⟨ts, .dead⟩
               let emitLoop (outLD_l : Nat)
                   (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs) : TFlat rs :=
                 let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                 let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                 let xs := splitTail hdr contMasks rotParams
                 let peelB := hdrPeelFlat dir true hdr contMasks rotParams b
                   (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
                 if isPartialMasks hdr contMasks then
                   let J_rot := outLD_l
                   let J_hdr := outLD_l + 1
                   let outLD' := outLD_l + 2
                   let b0 := match peelB with
                     | some (arm, iv', ie') =>
                       rewriteRotWithFlat true contP arm iv' ie' inLD_b
                         (inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrCont J_rot) J_hdr⟩)
                         outVD_b0 outLD'
                     | none => .hlt
                   let b1 := mkHdrCont J_rot (outVD + ts.length) outLD'
                     (toArgTup (Tup.levels ts outVD))
                   .group (sig := [rotSig hdr contMasks ts, ts])
                     (.cons b0 (.cons b1 .nil))
                     (rewriteRotWithFlat allowHdr entryP k inVD inVE
                       inLD_b (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
                 else
                   let J_rot := outLD_l
                   let outLD' := outLD_l + 1
                   let b0 := match peelB with
                     | some (arm, iv', ie') =>
                       rewriteRotWithFlat allowHdr contP arm iv' ie' inLD_b
                         (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD_b0 outLD'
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
                 let xsOpt := tupWiden ts xsMask (splitTail hdr hMasks exitParams)
                 let exitBlk := match hdrPeelFlat dir false hdr hMasks exitParams b
                     (inVD + ts.length) (insertTupEnv inVD inVE xsOpt) with
                   | some (arm, iv', ie') =>
                     rewriteRotWithFlat allowHdr exitP arm iv' ie'
                       inLD_b inLE_dead outVD_ex outLD_w
                   | none => .hlt
                 .group (sig := [exitSig hdr hMasks xsMask ts])
                   (.cons exitBlk .nil)
                   (emitLoop outLD_w fun J_rot curVD curLD args =>
                     hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                       dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks b
                       (inVD + ts.length) (insertTupEnv inVD inVE (someArgsToOpt args))
                       inLD_b inLE_dead curVD curLD
                       (fun od rotArgs => .jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                       (fun _ _ _ od exArgs =>
                         .jump (idxLabel curLD J_exit) (idxArgs od exArgs))))
              (fun _ _ => .hlt)))
    (fun dir hdr contMasks exitMode joinMask joinP contP exitP entryP =>
      TFlat.casesOn (motive_1 := fun _ => R) tf hl hs hs hld hst hc hct hci hsa hjz hjp hrt hex .hlt
        (fun bs k =>
          TBlocks.casesOn (motive_2 := fun _ _ => R) bs .hlt fun {ts} {_} b bs' =>
            TBlocks.casesOn (motive_2 := fun _ _ => R) bs'
              (Option.casesOn (asSingleJoinGroup b) .hlt fun jg =>
                let tsJoin := jg.1
                let joinBody := jg.2.1
                let hdrBody := jg.2.2
                let joinParams := Tup.levels (filterTys ts joinMask ++ tsJoin) outVD
                let splitJ := tupSplit (filterTys ts joinMask) joinParams
                let xsOpt := tupWiden ts joinMask splitJ.1
                let inLD_j := inLD + 1
                let inLD_b := inLD + 2
                let inLE_dead := inLE.insert inLD ⟨ts, .dead⟩
                let inLE_jDead := inLE_dead.insert inLD_j ⟨tsJoin, .dead⟩
                let outVD_j := outVD + (filterTys ts joinMask ++ tsJoin).length
                let outLD_loop := outLD + 1
                let joinBlk := rewriteRotWithFlat allowHdr joinP joinBody
                  (inVD + ts.length + tsJoin.length)
                  (insertTupEnv (inVD + ts.length) (insertTupEnv inVD inVE xsOpt)
                    (someVarsToOpt splitJ.2))
                  inLD_b inLE_jDead outVD_j outLD_loop
                let mkJoinFlat (args : Tup (Arg K) ts) : RotLFlat rs tsJoin :=
                  .expand fun od ld joinArgs =>
                    .jump (idxLabel ld outLD)
                      (idxArgs od (tupAppend (tupSelectArgs ts joinMask args) joinArgs))
                let emitLoop (outLD_l : Nat)
                    (mkHdrCont : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs) : TFlat rs :=
                  let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
                  let outVD_b0 := outVD + (rotSig hdr contMasks ts).length
                  let xs := splitTail hdr contMasks rotParams
                  let xsArgs := toArgTup xs
                  let peelB := hdrPeelFlat dir true hdr contMasks rotParams hdrBody
                    (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs))
                  if isPartialMasks hdr contMasks then
                    let J_rot := outLD_l
                    let J_hdr := outLD_l + 1
                    let outLD' := outLD_l + 2
                    let b0 := match peelB with
                      | some (arm, iv', ie') =>
                        rewriteRotWithFlat true contP arm iv' ie' inLD_b
                          ((inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrCont J_rot) J_hdr⟩).insert
                            inLD_j ⟨tsJoin, mkJoinFlat xsArgs⟩)
                          outVD_b0 outLD'
                      | none => .hlt
                    let b1 := mkHdrCont J_rot (outVD + ts.length) outLD'
                      (toArgTup (Tup.levels ts outVD))
                    .group (sig := [rotSig hdr contMasks ts, ts])
                      (.cons b0 (.cons b1 .nil))
                      (rewriteRotWithFlat allowHdr entryP k inVD inVE
                        inLD_j (inLE.insert inLD ⟨ts, .expand (mkHdrCont J_rot)⟩) outVD outLD')
                  else
                    let J_rot := outLD_l
                    let outLD' := outLD_l + 1
                    let b0 := match peelB with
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
                    let xsOptE := tupWiden ts xsMask (splitTail hdr hMasks exitParams)
                    let inLE_hx :=
                      inLE_dead.insert inLD_j ⟨tsJoin, mkJoinFlat (optVarsToArgs xsOptE)⟩
                    let exitBlk := match hdrPeelFlat dir false hdr hMasks exitParams hdrBody
                        (inVD + ts.length) (insertTupEnv inVD inVE xsOptE) with
                      | some (arm, iv', ie') =>
                        rewriteRotWithFlat allowHdr exitP arm iv' ie'
                          inLD_b inLE_hx outVD_ex outLD_w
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
                          (fun _ _ _ od exArgs =>
                            .jump (idxLabel curLD J_exit) (idxArgs od exArgs)))
                .group (sig := [filterTys ts joinMask ++ tsJoin])
                  (.cons joinBlk .nil) bodyAfterJoin)
              (fun _ _ => .hlt)))
termination_by structural plan
where
  /-- Block-list companion of `rewriteRotWithFlat`. -/
  rewriteKeepBFlat {rs : List Ty} (allowHdr : Bool) (ps : List RotPlan)
      {sig : List (List Ty)} (tb : TBlocks rs sig) (inVD : Nat)
      (inVE : Trie ((t : Ty) × OptArg K t))
      (inLD : Nat) (inLE : Trie ((ts : List Ty) × RotLFlat rs ts))
      (outVD outLD : Nat) : TBlocks rs sig :=
    List.casesOn ps (flatBlocksFlat tb inVD inVE inLD inLE outVD outLD) fun p ps' =>
      TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs s) tb .nil fun {ts} {_} b bs =>
        let xs := Tup.levels ts outVD
        .cons
          (rewriteRotWithFlat allowHdr p b (inVD + ts.length)
            (insertTupEnv inVD inVE (someVarsToOpt xs)) inLD inLE (outVD + ts.length) outLD)
          (rewriteKeepBFlat allowHdr ps' bs inVD inVE inLD inLE outVD outLD)
  termination_by structural ps

/-! ## Phase 1: Untrusted linear-time `TFlat` planner (`buildRotPlan`) -/

/-- Sorted sparse map `(depth, count)` tracking jump counts to enclosing labels. -/
abbrev JumpCounts := List (Nat × Nat)

/-- Insert `(d₁, c₁)` merged with `cont` (the recursive merge on the left tail) into sorted
`JumpCounts` by structural recursion. -/
def mergeJumpsInsert (d₁ c₁ : Nat) (cont : JumpCounts → JumpCounts) (ys : JumpCounts) :
    JumpCounts :=
  List.casesOn ys ((d₁, c₁) :: cont []) fun p rest =>
    if d₁ < p.1 then (d₁, c₁) :: cont (p :: rest)
    else if p.1 < d₁ then p :: mergeJumpsInsert d₁ c₁ cont rest
    else (d₁, c₁ + p.2) :: cont rest
termination_by structural ys

/-- Sum two `JumpCounts` maps in `O(#entries)` via pure structural recursion. -/
def mergeJumps (xs ys : JumpCounts) : JumpCounts :=
  List.casesOn xs ys fun p rest => mergeJumpsInsert p.1 p.2 (mergeJumps rest) ys
termination_by structural xs

/-- Shift jump counts outward across a `sig.length`-label `.group` binder. -/
def shiftJumps (n : Nat) (jc : JumpCounts) : JumpCounts :=
  jc.filterMap fun p => if p.1 < n then none else some (p.1 - n, p.2)

/-- Query jump count to relative label index `d`. -/
def getJumpCount (d : Nat) (jc : JumpCounts) : Nat :=
  List.casesOn jc 0 fun p rest =>
    if p.1 == d then p.2 else if p.1 < d then getJumpCount d rest else 0
termination_by structural jc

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
def addIdxArgs (nv : Nat) {ts : List Ty} : Tup (Arg K) ts → Trie Unit → Trie Unit :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Trie Unit → Trie Unit) ts
    (fun _ s => s)
    (fun _ _ xs s =>
      let s' := addIdxArgs nv xs.2 s
      Arg.casesOn xs.1 (fun idx => if idx < nv then s'.insert (nv - 1 - idx) () else s')
        (fun _ => s'))
termination_by structural ts

/-- Compute per-parameter liveness mask for `[lvl .. lvl + len)` against `s`. -/
def liveMaskOf (lvl len : Nat) (s : Trie Unit) : List Bool :=
  Nat.casesOn len [] fun n => (s.find? lvl).isSome :: liveMaskOf (lvl + 1) n s
termination_by structural len

/-- Compute liveness masks per header step starting at `lvl`. -/
def hdrMasksOf (lvl : Nat) (s : Trie Unit) (hdr : HdrPlan) : List (List Bool) :=
  List.casesOn hdr [] fun st ss =>
    liveMaskOf lvl st.tys.length s :: hdrMasksOf (lvl + st.tys.length) s ss
termination_by structural hdr

/-- Count `true` bits across a list of boolean masks. -/
def countTrues (ms : List (List Bool)) : Nat :=
  ms.foldl (fun acc m => m.foldl (fun a b => if b then a + 1 else a) acc) 0

mutual
/-- Whether `tf` contains at least one `.jump` targeting label index `tgt`. -/
def hasBackJump {rs : List Ty} (tgt : Nat) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ k => hasBackJump tgt k) (fun _ k => hasBackJump tgt k) (fun _ k => hasBackJump tgt k)
    (fun _ _ k => hasBackJump tgt k) (fun _ _ k => hasBackJump tgt k)
    (fun _ _ _ _ k _ => hasBackJump tgt k) (fun _ _ _ _ _ k => hasBackJump tgt k)
    (fun _ _ _ _ k => hasBackJump tgt k) (fun _ _ _ _ k => hasBackJump tgt k)
    (fun _ t e => hasBackJump tgt t || hasBackJump tgt e)
    (fun j _ => j == tgt) (fun _ => false) (fun _ _ _ => false) false
    (fun {sig} bs k =>
      hasBackJumpB (tgt + sig.length) bs || hasBackJump (tgt + sig.length) k)
termination_by structural tf

/-- Block-list companion for `hasBackJump`. -/
def hasBackJumpB {rs : List Ty} {sig : List (List Ty)} (tgt : Nat) (tb : TBlocks rs sig) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb false fun b bs =>
    hasBackJump tgt b || hasBackJumpB tgt bs
termination_by structural tb
end

mutual
/-- Count `.jump` occurrences targeting label `tgt` inside `tf`. -/
def countBackJumps {rs : List Ty} (tgt : Nat) (tf : TFlat rs) : Nat :=
  TFlat.casesOn (motive_1 := fun _ => Nat) tf
    (fun _ k => countBackJumps tgt k) (fun _ k => countBackJumps tgt k)
    (fun _ k => countBackJumps tgt k) (fun _ _ k => countBackJumps tgt k)
    (fun _ _ k => countBackJumps tgt k) (fun _ _ _ _ k _ => countBackJumps tgt k)
    (fun _ _ _ _ _ k => countBackJumps tgt k) (fun _ _ _ _ k => countBackJumps tgt k)
    (fun _ _ _ _ k => countBackJumps tgt k)
    (fun _ t e => countBackJumps tgt t + countBackJumps tgt e)
    (fun j _ => if j == tgt then 1 else 0) (fun _ => 0) (fun _ _ _ => 0) 0
    (fun {sig} bs k =>
      countBackJumpsB (tgt + sig.length) bs + countBackJumps (tgt + sig.length) k)
termination_by structural tf

/-- Block-list companion for `countBackJumps`. -/
def countBackJumpsB {rs : List Ty} {sig : List (List Ty)} (tgt : Nat) (tb : TBlocks rs sig) : Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => Nat) tb 0 fun b bs =>
    countBackJumps tgt b + countBackJumpsB tgt bs
termination_by structural tb
end

/-- Peel `hdr` down a `TFlat` loop body and extract the `contArm` subtree (`dir = true` -> `t`,
`dir = false` -> `e`). -/
def peelTFlatHdr {rs : List Ty} (hdr : HdrPlan) (dir : Bool) (tf : TFlat rs) : Option (TFlat rs) :=
  let R := Option (TFlat rs)
  let nl : ∀ {ts : List Ty}, Op K ts → TFlat rs → R := fun _ _ => none
  let ns : Sym → TFlat rs → R := fun _ _ => none
  let nld : Ty → Arg K i64 → TFlat rs → R := fun _ _ _ => none
  let nst : ∀ {t : Ty}, Arg K t → Arg K i64 → TFlat rs → R := fun _ _ _ => none
  let nc : Sym → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → InlineHint → R :=
    fun _ _ _ _ _ _ => none
  let nct : CallTable → ∀ {as : List Ty}, List Ty → Arg K i32 → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ _ => none
  let nci : Arg K i64 → ∀ {as : List Ty}, List Ty → Tup (Arg K) as → TFlat rs → R :=
    fun _ _ _ _ _ => none
  let nsa : Nat → Nat → List Ty → TFlat rs → TFlat rs → R := fun _ _ _ _ _ => none
  let njz : Arg K .bool → TFlat rs → TFlat rs → R := fun _ _ _ => none
  let njp : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → R := fun _ _ => none
  let nrt : Tup (Arg K) rs → R := fun _ => none
  let nex : Sym → ∀ {as : List Ty}, Tup (Arg K) as → R := fun _ _ _ => none
  let ngr : ∀ {sig : List (List Ty)}, TBlocks rs sig → TFlat rs → R := fun _ _ => none
  List.casesOn hdr
    (TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci nsa
      (fun _ t e => some (if dir then t else e)) njp nrt nex none ngr)
    (fun st ss =>
      HdrStep.casesOn st
        (fun _ => TFlat.casesOn (motive_1 := fun _ => R) tf (fun _ k => peelTFlatHdr ss dir k)
          ns ns nld nst nc nct nci nsa njz njp nrt nex none ngr)
        (fun _ => TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns
          (fun _ _ k => peelTFlatHdr ss dir k) nst nc nct nci nsa njz njp nrt nex none ngr)
        (fun tdir => TFlat.casesOn (motive_1 := fun _ => R) tf nl ns ns nld nst nc nct nci nsa
          (fun _ t e => peelTFlatHdr ss dir (if tdir then t else e)) njp nrt nex none ngr))
termination_by structural hdr

/-- Wrap `child` in `ctor` if any keep-mark or rotation lies below it; else collapse to `.leaf`. -/
def wrapStepPlan (ctor : RotPlan → RotPlan) (child : RotPlan) (kp : Nat) : RotPlan :=
  if kp > 0 || child.hasRot then ctor child else .leaf

mutual
/-- Rewrite `plan` over `tf` (`contArm`), replacing direct `.jnz` cold early-`continue` back-edges
(whose sibling arm still jumps to `tgt`) with `keepJumpPlan`, returning
`(plan', expCount, keepCount)`. -/
def markColdContJumps {rs : List Ty} (tgt : Nat) (tf : TFlat rs) (p : RotPlan) :
    RotPlan × Nat × Nat :=
  let d1 : RotPlan → RotPlan := fun _ => .leaf
  let d2 : RotPlan → RotPlan → RotPlan := fun _ _ => .leaf
  let d7 : Bool → HdrPlan → List (List Bool) → ExitMode → RotPlan → RotPlan → RotPlan → RotPlan :=
    fun _ _ _ _ _ _ _ => .leaf
  let d9 : Bool → HdrPlan → List (List Bool) → ExitMode → List Bool →
      RotPlan → RotPlan → RotPlan → RotPlan → RotPlan := fun _ _ _ _ _ _ _ _ _ => .leaf
  let getLet := RotPlan.casesOn p .leaf id d1 d1 d1 d2 (fun _ _ => .leaf) d7 d9
  let getLoad := RotPlan.casesOn p .leaf d1 id d1 d1 d2 (fun _ _ => .leaf) d7 d9
  let getStore := RotPlan.casesOn p .leaf d1 d1 id d1 d2 (fun _ _ => .leaf) d7 d9
  let getCall := RotPlan.casesOn p .leaf d1 d1 d1 id d2 (fun _ _ => .leaf) d7 d9
  let getJnz : RotPlan × RotPlan :=
    let dp : RotPlan → RotPlan × RotPlan := fun _ => (.leaf, .leaf)
    RotPlan.casesOn p (.leaf, .leaf) dp dp dp dp (fun a b => (a, b)) (fun _ _ => (.leaf, .leaf))
      (fun _ _ _ _ _ _ _ => (.leaf, .leaf)) (fun _ _ _ _ _ _ _ _ _ => (.leaf, .leaf))
  let isJmpTgt (x : TFlat rs) : Bool :=
    TFlat.casesOn (motive_1 := fun _ => Bool) x
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
      (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
      (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
      (fun j _ => j == tgt) (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
  let wrap (ctor : RotPlan → RotPlan) (r : RotPlan × Nat × Nat) : RotPlan × Nat × Nat :=
    (wrapStepPlan ctor r.1 r.2.2, r.2.1, r.2.2)
  TFlat.casesOn (motive_1 := fun _ => RotPlan × Nat × Nat) tf
    (fun _ k => wrap .letP (markColdContJumps tgt k getLet))
    (fun _ k => wrap .loadP (markColdContJumps tgt k getLoad))
    (fun _ k => wrap .loadP (markColdContJumps tgt k getLoad))
    (fun _ _ k => wrap .loadP (markColdContJumps tgt k getLoad))
    (fun _ _ k => wrap .storeP (markColdContJumps tgt k getStore))
    (fun _ _ _ _ k _ => wrap .callP (markColdContJumps tgt k getCall))
    (fun _ _ _ _ _ k => wrap .callP (markColdContJumps tgt k getCall))
    (fun _ _ _ _ k => wrap .callP (markColdContJumps tgt k getCall))
    (fun _ _ _ _ k =>
      let rk := markColdContJumps tgt k getJnz.2
      let p' := if rk.2.2 > 0 || getJnz.1.hasRot || rk.1.hasRot then .jnzP getJnz.1 rk.1 else .leaf
      (p', rk.2.1, rk.2.2))
    (fun _ t e =>
      let rt := if isJmpTgt t && hasBackJump tgt e then (keepJumpPlan, 0, 1)
        else markColdContJumps tgt t getJnz.1
      let re := if isJmpTgt e && hasBackJump tgt t then (keepJumpPlan, 0, 1)
        else markColdContJumps tgt e getJnz.2
      let kp := rt.2.2 + re.2.2
      let p' := if kp > 0 || rt.1.hasRot || re.1.hasRot then .jnzP rt.1 re.1 else .leaf
      (p', rt.2.1 + re.2.1, kp))
    (fun j _ => (.leaf, if j == tgt then 1 else 0, 0))
    (fun _ => (.leaf, 0, 0)) (fun _ _ _ => (.leaf, 0, 0)) (.leaf, 0, 0)
    (fun {sig} bs k =>
      let keepCase (bsP0 : List RotPlan) (kP0 : RotPlan) : RotPlan × Nat × Nat :=
        let rb := markColdContJumpsB (tgt + sig.length) bs bsP0
        let rk := markColdContJumps (tgt + sig.length) k kP0
        let kp := rb.2.2 + rk.2.2
        let p' :=
          if kp > 0 || RotPlan.listHasRot rb.1 || rk.1.hasRot then .groupKeep rb.1 rk.1 else .leaf
        (p', rb.2.1 + rk.2.1, kp)
      let fallback (_ : Unit) := keepCase [] .leaf
      RotPlan.casesOn p (fallback ()) (fun _ => fallback ()) (fun _ => fallback ())
        (fun _ => fallback ()) (fun _ => fallback ()) (fun _ _ => fallback ()) keepCase
        (fun dir' hdr' cm' xm' contP' exitP' entryP' =>
          TBlocks.casesOn (motive_2 := fun _ _ => RotPlan × Nat × Nat) bs (fallback ())
            fun b' bs' =>
            TBlocks.casesOn (motive_2 := fun _ _ => RotPlan × Nat × Nat) bs'
              (let rk := markColdContJumps (tgt + 1) k entryP'
               (.groupRot dir' hdr' cm' xm' contP' exitP' rk.1,
                countBackJumps (tgt + 1) b' + rk.2.1, rk.2.2))
              (fun _ _ => fallback ()))
        (fun dir' hdr' cm' xm' jm' joinP' contP' exitP' entryP' =>
          TBlocks.casesOn (motive_2 := fun _ _ => RotPlan × Nat × Nat) bs (fallback ())
            fun b' bs' =>
            TBlocks.casesOn (motive_2 := fun _ _ => RotPlan × Nat × Nat) bs'
              (let rk := markColdContJumps (tgt + 1) k entryP'
               (.groupRotJoin dir' hdr' cm' xm' jm' joinP' contP' exitP' rk.1,
                countBackJumps (tgt + 1) b' + rk.2.1, rk.2.2))
              (fun _ _ => fallback ())))
termination_by structural tf

/-- Block-list companion for `markColdContJumps`. -/
def markColdContJumpsB {rs : List Ty} (tgt : Nat) {sig : List (List Ty)}
    (tb : TBlocks rs sig) (ps : List RotPlan) : List RotPlan × Nat × Nat :=
  TBlocks.casesOn (motive_2 := fun _ _ => List RotPlan × Nat × Nat) tb ([], 0, 0) fun b bs =>
    let rb := markColdContJumps tgt b (ps.headD .leaf)
    let rbs := markColdContJumpsB tgt bs ps.tail
    (rb.1 :: rbs.1, rb.2.1 + rbs.2.1, rb.2.2 + rbs.2.2)
termination_by structural tb
end

/-- Shared full/partial tail-edge rotation cost/legality chooser parameterized over loop label
`loopLbl`, outer-jump shift `outerShift`, duplication cap `budget`, exit-mask adjustment
`adjustXsMask`, peel target `peelTarget`, and plan constructor `mkPlan`. -/
def decideRotCore {rs : List Ty} (cfg : RotConfig) (ts : List Ty) (nv loopLbl outerShift : Nat)
    (budget : Nat) (adjustXsMask : List Bool → List Bool) (peelTarget : TFlat rs)
    (cand : HdrCand) (infoK : PlanInfo)
    (mkPlan : Bool → List (List Bool) → ExitMode → ArmSnap → ArmSnap → RotPlan → RotPlan) :
    Option RotPlan :=
  let hasLd := cand.hdr.any fun s => HdrStep.casesOn s (fun _ => false) (fun _ => true)
    (fun _ => false)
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
  Option.casesOn dir? none fun dir =>
    let backJumps := if dir then jT else jE
    let contInfo := if dir then ti else ei
    let exitInfo := if dir then ei else ti
    let entryJumps := getJumpCount 0 infoK.jumps
    let condBack := getJumpCount loopLbl contInfo.condJumps
    let minContSz := if hasLd && cand.hdrTests == 0 then 1 else 2
    let sameExitTarget :=
      cand.hdrTests == 0 ||
        (cand.testExitJumps.isEmpty && exitInfo.jumps.isEmpty) ||
        List.casesOn cand.testExitJumps false fun p1 r1 =>
          List.casesOn r1
            (List.casesOn exitInfo.jumps false fun p2 r2 =>
              List.casesOn r2 (p1.1 == p2.1) fun _ _ => false)
            (fun _ _ => false)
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
          Option.casesOn (peelTFlatHdr cand.hdr dir peelTarget) none fun contArm =>
            let r := markColdContJumps loopLbl contArm contInfo.plan
            let partialGrowth :=
              (entryJumps + r.2.1) * dupPerEdge + (if useWrap then 2 else 0)
            if r.2.2 > 0 && r.2.1 > 0 && r.2.1 ≤ cfg.maxBackJumps &&
                partialGrowth ≤ budget then
              some (mkPlan dir (contMasks ++ [[]]) exitMode contInfo exitInfo r.1)
            else none
        else none

/-- Count `.load` steps inside `hdr`. -/
def countHdrLoads (hdr : HdrPlan) : Nat :=
  List.casesOn hdr 0 fun s ss =>
    HdrStep.casesOn s (fun _ => countHdrLoads ss) (fun _ => 1 + countHdrLoads ss)
      (fun _ => countHdrLoads ss)
termination_by structural hdr

/-- Choose full or partial tail-edge rotation for a single-block `.group (sig := [ts])` given
body `b`, `cand : HdrCand`, and continuation `infoK`. -/
def decideRot {rs : List Ty} (cfg : RotConfig) (ts : List Ty) (nv : Nat) (b : TFlat rs)
    (cand : HdrCand) (infoK : PlanInfo) : Option RotPlan :=
  let opCap := if cand.hdrTests == 0 then cfg.maxHdrOps else cfg.maxJoinHdrOps
  let backs := getJumpCount 0 cand.armT.jumps + getJumpCount 0 cand.armE.jumps
  if cand.hdrTests > cfg.maxHdrTests || cand.hdrOps > opCap then none
  else if cand.hdrTests > 0 && (backs > 1 || countHdrLoads cand.hdr > 1) then none
  else
    Option.casesOn
      (decideRotCore cfg ts nv 0 1 cfg.dupBudget id b cand infoK
        fun dir cMs xm _ ei cP => .groupRot dir cand.hdr cMs xm cP ei.plan infoK.plan)
      none
      fun rp =>
        let keep := some rp
        let d1 : RotPlan → Option RotPlan := fun _ => keep
        RotPlan.casesOn rp keep d1 d1 d1 d1 (fun _ _ => keep) (fun _ _ => keep)
          (fun _ _ cMs _ _ _ _ => if cand.hdrTests > 0 && countTrues cMs > 2 then none else keep)
          (fun _ _ _ _ _ _ _ _ _ => keep)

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
def isJumpZero {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun j _ => j == 0) (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)

/-- Prepend a header step to each candidate below `opCap` by direct structural recursion. -/
def prependStepCands (st : HdrStep) (opCap : Nat) (cs : List HdrCand) : List HdrCand :=
  List.casesOn cs [] fun c rest =>
    let rest' := prependStepCands st opCap rest
    if c.hdrOps < opCap then { c with hdr := st :: c.hdr, hdrOps := c.hdrOps + 1 } :: rest'
    else rest'
termination_by structural cs

/-- Chain `.test tdir` onto at most `fuel` candidates below `maxT`, ending with `tail`. -/
def chainTestCands (maxT : Nat) (tdir : Bool) (exJumps : JumpCounts) (exSz : Nat)
    (cs : List HdrCand) (fuel : Nat) (tail : List HdrCand) : List HdrCand :=
  List.casesOn cs tail fun c' rest =>
    Nat.casesOn fuel tail fun fuel' =>
      if c'.hdrTests < maxT then
        { c' with
          hdr := .test tdir :: c'.hdr
          hdrTests := c'.hdrTests + 1
          testExitJumps := mergeJumps exJumps c'.testExitJumps
          testExitSize := exSz + c'.testExitSize } ::
          chainTestCands maxT tdir exJumps exSz rest fuel' tail
      else chainTestCands maxT tdir exJumps exSz rest (fuel' + 1) tail
termination_by structural cs

mutual
/-- Strictly linear single-pass bottom-up analyzer on `TFlat rs`: computes rotation plans,
liveness, jump counts, straight-line and chained `&&`-header candidates (deepest-header first,
bounded by `maxJoinHdrOps` / `maxHdrTests`), and inner single-block `.group` summaries without
re-traversing subtrees (`PlanInfo.casesOn` destructuring keeps call-by-name `whnf` `O(n)` too). -/
def analyzeTFlat (cfg : RotConfig) {rs : List Ty} (nv : Nat) (tf : TFlat rs) : PlanInfo :=
  let getJump (x : TFlat rs) (defJ : JumpCounts) : JumpCounts :=
    TFlat.casesOn (motive_1 := fun _ => JumpCounts) x
      (fun _ _ => defJ) (fun _ _ => defJ) (fun _ _ => defJ) (fun _ _ _ => defJ)
      (fun _ _ _ => defJ) (fun _ _ _ _ _ _ => defJ) (fun _ _ _ _ _ _ => defJ)
      (fun _ _ _ _ _ => defJ) (fun _ _ _ _ _ => defJ) (fun _ _ _ => defJ)
      (fun j _ => [(j, 1)]) (fun _ => defJ) (fun _ _ _ => defJ) defJ (fun _ _ => defJ)
  let getInnerHdr (x : TFlat rs) : Option (TFlat rs) :=
    TFlat.casesOn (motive_1 := fun _ => Option (TFlat rs)) x
      (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
      (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none
      (fun bs hdrBody =>
        TBlocks.casesOn (motive_2 := fun _ _ => Option (TFlat rs)) bs none fun _ bs' =>
          TBlocks.casesOn (motive_2 := fun _ _ => Option (TFlat rs)) bs' (some hdrBody)
            fun _ _ => none)
  TFlat.casesOn (motive_1 := fun _ => PlanInfo) tf
    (fun {ts} op k =>
      PlanInfo.casesOn (analyzeTFlat cfg (nv + ts.length) k)
        fun kp kr ksz kng kmc kl kj kcj kcands _ =>
          let opCap := Nat.max cfg.maxHdrOps cfg.maxJoinHdrOps
          let cands := if isSafeHdrOp op.code then prependStepCands (.let_ ts) opCap kcands else []
          ⟨if kr then .letP kp else .leaf, kr, 1 + ksz, kng, kmc,
            addIdxArgs nv op.args kl, kj, kcj, cands, none⟩)
    (fun _ k =>
      PlanInfo.casesOn (analyzeTFlat cfg (nv + 1) k) fun kp kr ksz kng kmc kl kj kcj _ _ =>
        ⟨if kr then .loadP kp else .leaf, kr, 1 + ksz, kng, kmc, kl, kj, kcj, [], none⟩)
    (fun _ k =>
      PlanInfo.casesOn (analyzeTFlat cfg (nv + 1) k) fun kp kr ksz kng kmc kl kj kcj _ _ =>
        ⟨if kr then .loadP kp else .leaf, kr, 1 + ksz, kng, kmc, kl, kj, kcj, [], none⟩)
    (fun t a k =>
      PlanInfo.casesOn (analyzeTFlat cfg (nv + 1) k) fun kp kr ksz kng _ kl kj kcj kcands _ =>
        let opCap := Nat.max cfg.maxHdrOps cfg.maxJoinHdrOps
        let cands := prependStepCands (.load t) opCap kcands
        ⟨if kr then .loadP kp else .leaf, kr, 1 + ksz, kng, true,
          addIdxArgs nv (ts := [i64]) (a, ()) kl, kj, kcj, cands, none⟩)
    (fun v a k =>
      PlanInfo.casesOn (analyzeTFlat cfg nv k) fun kp kr ksz kng _ kl kj kcj _ _ =>
        let l := addIdxArgs nv (ts := [_, i64]) (v, a, ()) kl
        ⟨if kr then .storeP kp else .leaf, kr, 1 + ksz, kng, true, l, kj, kcj, [], none⟩)
    (fun _ _ bs args k _ =>
      PlanInfo.casesOn (analyzeTFlat cfg (nv + bs.length) k) fun kp kr ksz kng _ kl kj kcj _ _ =>
        ⟨if kr then .callP kp else .leaf, kr, 1 + ksz, kng, true,
          addIdxArgs nv args kl, kj, kcj, [], none⟩)
    (fun _ _ bs idx args k =>
      PlanInfo.casesOn (analyzeTFlat cfg (nv + bs.length) k) fun kp kr ksz kng _ kl kj kcj _ _ =>
        let l := addIdxArgs nv (ts := [i32]) (idx, ()) (addIdxArgs nv args kl)
        ⟨if kr then .callP kp else .leaf, kr, 1 + ksz, kng, true, l, kj, kcj, [], none⟩)
    (fun fn _ bs args k =>
      PlanInfo.casesOn (analyzeTFlat cfg (nv + bs.length) k) fun kp kr ksz kng _ kl kj kcj _ _ =>
        let l := addIdxArgs nv (ts := [i64]) (fn, ()) (addIdxArgs nv args kl)
        ⟨if kr then .callP kp else .leaf, kr, 1 + ksz, kng, true, l, kj, kcj, [], none⟩)
    (fun _ _ ts body k =>
      PlanInfo.casesOn (analyzeTFlat cfg (nv + 1) body) fun bp br bsz bng _ bl _ _ _ _ =>
        PlanInfo.casesOn (analyzeTFlat cfg (nv + ts.length) k)
          fun kp kr ksz kng _ kl kj kcj _ _ =>
            let hr := br || kr
            ⟨if hr then .jnzP bp kp else .leaf, hr, 1 + bsz + ksz, bng && kng, true,
              trieUnion bl kl, kj, kcj, [], none⟩)
    (fun c t e =>
      PlanInfo.casesOn (analyzeTFlat cfg nv t) fun tp tr tsz tng tmc tl tj tcj tcands _ =>
        PlanInfo.casesOn (analyzeTFlat cfg nv e) fun ep er esz eng emc el ej ecj ecands _ =>
          let ct := getJump t tcj
          let ce := getJump e ecj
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
          ⟨if hr then .jnzP tp ep else .leaf, hr, 1 + tsz + esz, tng && eng, tmc || emc, l,
            mergeJumps tj ej, mergeJumps ct ce, outCands, none⟩)
    (fun j args =>
      ⟨.leaf, false, 1, true, false, addIdxArgs nv args .empty, [(j, 1)], [], [], none⟩)
    (fun vs => ⟨.leaf, false, 1, true, false, addIdxArgs nv vs .empty, [], [], [], none⟩)
    (fun _ _ args => ⟨.leaf, false, 1, true, false, addIdxArgs nv args .empty, [], [], [], none⟩)
    ⟨.leaf, false, 1, true, false, .empty, [], [], [], none⟩
    (fun {sig} bs k =>
      let general (rb : List RotPlan × Bool × Nat × Trie Unit × JumpCounts × JumpCounts)
          (rk : PlanInfo) : PlanInfo :=
        PlanInfo.casesOn rk fun kp kr ksz _ _ kl kj kcj _ _ =>
          let hr := rb.2.1 || kr
          ⟨if hr then .groupKeep rb.1 kp else .leaf, hr, 1 + rb.2.2.1 + ksz, false, true,
            trieUnion rb.2.2.2.1 kl,
            shiftJumps sig.length (mergeJumps rb.2.2.2.2.1 kj),
            shiftJumps sig.length (mergeJumps rb.2.2.2.2.2 kcj), [], none⟩
      TBlocks.casesOn (motive_2 := fun _ _ => PlanInfo) bs
        (general ([], false, 0, .empty, [], []) (analyzeTFlat cfg nv k))
        fun {ts} {_} b bs' =>
          TBlocks.casesOn (motive_2 := fun _ _ => PlanInfo) bs'
            (PlanInfo.casesOn (analyzeTFlat cfg (nv + ts.length) b)
              fun bp br bsz _ _ bl bj bcj bcands bjg =>
                let ki := analyzeTFlat cfg nv k
                PlanInfo.casesOn ki fun kp kr ksz _ _ kl kj kcj kcands _ =>
                  let totLive := trieUnion bl kl
                  let outJumps := shiftJumps 1 (mergeJumps bj kj)
                  let outCond := shiftJumps 1 (mergeJumps bcj kcj)
                  let totSize := 1 + bsz + ksz
                  let baseRp? := bcands.findSome? fun cand => decideRot cfg ts nv b cand ki
                  let rp? := Option.casesOn baseRp?
                    (Option.casesOn bjg none fun jg =>
                      Option.casesOn (getInnerHdr b) none fun hdrBody =>
                        if getJumpCount 0 jg.joinJumps == 0 &&
                            getJumpCount 1 jg.joinJumps == 0 then
                          let joinMask := liveMaskOf nv ts.length jg.joinLive
                          jg.hdrCands.findSome? fun cand =>
                            decideRotJoin cfg ts nv joinMask jg.joinPlan hdrBody cand ki
                        else none)
                    some
                  let jg : JoinGroupInfo := ⟨bp, bl, bj, kcands⟩
                  Option.casesOn rp?
                    (let hr := br || kr
                     ⟨if hr then .groupKeep [bp] kp else .leaf, hr, totSize, false, true,
                       totLive, outJumps, outCond, [], some jg⟩)
                    fun rp =>
                      ⟨rp, true, totSize, false, true, totLive, outJumps, outCond, [], some jg⟩)
            fun {ts2} {_} b2 bs2 =>
              PlanInfo.casesOn (analyzeTFlat cfg (nv + ts.length) b)
                fun bp br bsz _ _ bl bj bcj _ _ =>
                  PlanInfo.casesOn (analyzeTFlat cfg (nv + ts2.length) b2)
                    fun bp2 br2 bsz2 _ _ bl2 bj2 bcj2 _ _ =>
                      let rrest := analyzeTBlocks cfg nv bs2
                      let rb := (bp :: bp2 :: rrest.1, br || br2 || rrest.2.1,
                        bsz + bsz2 + rrest.2.2.1,
                        trieUnion bl (trieUnion bl2 rrest.2.2.2.1),
                        mergeJumps bj (mergeJumps bj2 rrest.2.2.2.2.1),
                        mergeJumps bcj (mergeJumps bcj2 rrest.2.2.2.2.2))
                      general rb (analyzeTFlat cfg nv k))
termination_by structural tf

/-- Block-list companion for `analyzeTFlat`. -/
def analyzeTBlocks (cfg : RotConfig) {rs : List Ty} (nv : Nat) {sig : List (List Ty)}
    (tb : TBlocks rs sig) :
    List RotPlan × Bool × Nat × Trie Unit × JumpCounts × JumpCounts :=
  TBlocks.casesOn
    (motive_2 := fun _ _ => List RotPlan × Bool × Nat × Trie Unit × JumpCounts × JumpCounts) tb
    ([], false, 0, .empty, [], [])
    fun {ts} {_} b bs =>
      PlanInfo.casesOn (analyzeTFlat cfg (nv + ts.length) b) fun bp br bsz _ _ bl bj bcj _ _ =>
        let r := analyzeTBlocks cfg nv bs
        (bp :: r.1, br || r.2.1, bsz + r.2.2.1, trieUnion bl r.2.2.2.1,
          mergeJumps bj r.2.2.2.2.1, mergeJumps bcj r.2.2.2.2.2)
termination_by structural tb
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
    Option.casesOn (validateRotPlanFlat plan tf as.length) tf fun _ =>
      let initE := insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))
      rewriteRotWithFlat false plan tf as.length initE 0 .empty as.length 0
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
  Option.casesOn (validateRotPlanFlat plan tf as.length) f fun _ =>
    let initE := OptFlatPlanKit.insertTupEnv 0 .empty (someVarsToOpt (Tup.levels as 0))
    denoteFunc (rewriteRotWithFlat false plan tf as.length initE 0 .empty as.length 0)

open LoopRotate in
/-- Perform `TFlat`-canonical CFG loop rotation on a closed function. -/
def Func.loopRotate {as rs : List Ty} (f : Func as rs) (cfg : RotConfig := defaultRotConfig) :
    Func as rs :=
  denoteFunc (loopRotateFlat as (reifyFunc f) cfg)

/-- Apply `Func.loopRotate` to a named function, preserving metadata. -/
def Fn.loopRotate (fn : Fn) (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig) : Fn :=
  ⟨fn.name, fn.as, fn.rs, Func.loopRotate fn.body cfg⟩

end LeanQbe.T
