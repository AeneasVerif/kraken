module

public import LeanQbe.T.CT.Refines
public import LeanQbe.T.TFlatShiftKit
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.TFlatShiftKitLemmas

/-!
# Static Forward Public-Flow Analysis Definitions & Trace Reconstruction (`CT/PublicFlowBase`)
Implements a sound, flow-sensitive static public-taint analysis over first-order de Bruijn `TFlat`
programs (`LeanQbe/T/Flat.lean`) for CT-by-default compilation (arXiv:2504.15550):
* **CT by default**: all function parameters, memory `.load` results, external `.call` return
  values, and IEEE-754 NaN-nondeterministic floating-point results start as secret (`false`).
* **Public seeds & forward propagation**:
  - Immediate constants (`.imm c`) are unconditionally public (`true`).
  - `OpCode.declassify t a` marks its output (and operand variable `a`) public (`true`), backed by
    `LeakEvent.publicVal t (toBits t v)` in `LeakTrace`.
  - Architectural address/branch leaks (`.load _ a`, `.store _ a`, `.prefetch _ a`, `.jnz c`)
    flow-sensitively upgrade operand `a` / `c` to public (`true`) in their continuations.
  - Deterministic opcodes (`OpCode.isDeterministic = true`) with all-public inputs propagate
    public (`true`) to all outputs (`OpCode.evalDet`).
  - Local `.group` blocks / loops use greatest-fixpoint parameter-mask inference
    (`inferPublicPlan`) paired with a fast total validator (`checkPubTFlat`), proving
    `inferPublicPlan_valid` unconditionally for every `TFlat`.
* **Soundness (`PublicFlow.sound`, `PublicFlow.sound_two_runs`, `PublicFlow.sound_ret`)**:
  every statically-public SSA variable's runtime value bound anywhere along execution (and every
  statically-public return value) is uniquely determined by the `LeakTrace` emitted so far.
-/
set_option autoImplicit false
@[expose] public section

namespace LeanQbe.T

/-- `true` for every `OpCode` whose output tuple is uniquely determined by its input operands
(excludes the 7 IEEE-754 NaN-payload-nondeterministic floating-point opcodes and
out-of-range-unspecified `fptoui`/`fptosi`). -/
def OpCode.isDeterministic {sig ts : List Ty} : OpCode sig ts → Bool
  | .fadd _ | .fsub _ | .fmul _ | .fdiv _ | .ffma _ | .fsqrt _ | .fcvt _ _ | .vfcvt _ _
  | .fptoui _ _ | .fptosi _ _ => false
  | _ => true
/-- Total deterministic value evaluator for `OpCode.isDeterministic = true` opcodes.
Matches the unique output witness of `OpCode.wp` whenever execution is defined. -/
def OpCode.evalDet : {sig ts : List Ty} → OpCode sig ts → Tup Val sig → Tup Val ts
  | _, _, .copy _, (a, ()) => (a, ())
  | _, _, .add t, (a, b, ()) => (lift2 (· + ·) (· ^^ ·) t a b, ())
  | _, _, .sub t, (a, b, ()) => (lift2 (· - ·) (· ^^ ·) t a b, ())
  | _, _, .mul t, (a, b, ()) => (lift2 (· * ·) (· && ·) t a b, ())
  | _, _, .neg t, (a, ()) => (lift1 (- ·) id t a, ())
  | _, _, .and t, (a, b, ()) => (lift2 (· &&& ·) (· && ·) t a b, ())
  | _, _, .or t, (a, b, ()) => (lift2 (· ||| ·) (· || ·) t a b, ())
  | _, _, .xor t, (a, b, ()) => (lift2 (· ^^^ ·) (· ^^ ·) t a b, ())
  | _, _, .not t, (a, ()) => (lift1 (~~~ ·) (! ·) t a, ())
  | _, _, .ternlog t imm, (a, b, c, ()) =>
    (lift3 (fun x y z => ternaryLogic x y z imm)
      (fun x y z => ternaryLogicBool x y z imm) t a b c, ())
  | _, _, .shl t, (a, b, ()) =>
    (lift2 (fun {n} x y => x <<< (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .lshr t, (a, b, ()) =>
    (lift2 (fun {n} x y => x >>> (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .ashr t, (a, b, ()) =>
    (lift2 (fun {n} x y => x.sshiftRight (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .rotl t, (a, b, ()) =>
    (lift2 (fun {n} x y => x.rotateLeft (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .rotr t, (a, b, ()) =>
    (lift2 (fun {n} x y => x.rotateRight (y.toNat % n)) (fun x _ => x) t a b, ())
  | _, _, .fshl n, (a, b, c, ()) =>
    ((((a ++ b) <<< (c.toNat % n)).extractLsb' n n), ())
  | _, _, .fshr n, (a, b, c, ()) =>
    ((((a ++ b) >>> (c.toNat % n)).extractLsb' 0 n), ())
  | _, _, .bswap t, (a, ()) => (lift1 bswapBits id t a, ())
  | _, _, .clz _, (a, ()) => (a.clz, ())
  | _, _, .cls n, (a, ()) => ((if a.msb then (~~~a).clz else a.clz) - 1#n, ())
  | _, _, .rbit _, (a, ()) => (a.reverse, ())
  | _, _, .ctz _, (a, ()) => (a.reverse.clz, ())
  | _, _, .popcnt _, (a, ()) => (a.cpop, ())
  | _, _, .cmp o t _ rfl, (a, b, ()) => (liftCmp o.evalBits o.evalBool t a b, ())
  | _, _, .select _, (c, a, b, ()) => (if c then a else b, ())
  | _, _, .blend t _ rfl, (c, a, b, ()) => (blendV t c a b, ())
  | _, _, .zext _ n, (a, ()) => (a.setWidth n, ())
  | _, _, .sext _ n, (a, ()) => (a.signExtend n, ())
  | _, _, .trunc _ n, (a, ()) => (a.setWidth n, ())
  | _, _, .ofBool n, (c, ()) => (BitVec.ofNat n c.toNat, ())
  | _, _, .addc n, (a, b, c, ()) =>
    (a + b + BitVec.ofNat n c.toNat, decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat), ())
  | _, _, .subb n, (a, b, c, ()) =>
    (a - b - BitVec.ofNat n c.toNat, decide (a.toNat < b.toNat + c.toNat), ())
  | _, _, .umulw n, (a, b, ()) =>
    (a * b, BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n), ())
  | _, _, .smulw n, (a, b, ()) =>
    (a * b, (BitVec.ofInt (n + n) (a.toInt * b.toInt)).extractLsb' n n, ())
  | _, _, .udiv _, (a, b, ()) => (a / b, ())
  | _, _, .sdiv _, (a, b, ()) => (a.sdiv b, ())
  | _, _, .urem _, (a, b, ()) => (a % b, ())
  | _, _, .srem _, (a, b, ()) => (a.srem b, ())
  | _, _, .udiv0 _, (a, b, ()) => (if b = 0 then 0 else a / b, ())
  | _, _, .sdiv0 _, (a, b, ()) => (if b = 0 then 0 else a.sdiv b, ())
  | _, _, .urem0 _, (a, b, ()) => (a % b, ())
  | _, _, .srem0 _, (a, b, ()) => (a.srem b, ())
  | _, _, .mkpair _ _, (a, b, ()) => ((a, b), ())
  | _, _, .unpair _ _, (p, ()) => (p.1, p.2, ())
  | _, _, .bitcast t u h, (a, ()) => (ofBits u ((toBits t a).cast h), ())
  | _, _, .shufd t imm, (a, ()) =>
    (if simd128Ok t then ofBits t (shuffleDwords (toBits t a) imm) else a, ())
  | _, _, .shufb t, (a, m, ()) =>
    (if simd128Ok t then ofBits t (shuffleBytes (toBits t a) (toBits t m)) else a, ())
  | _, _, .alignr t imm, (hi, lo, ()) =>
    (if simd128Ok t then ofBits t (alignBytes (toBits t hi) (toBits t lo) imm) else hi, ())
  | _, _, .blendw t imm, (a, b, ()) =>
    (if simd128Ok t then ofBits t (blendWords (toBits t a) (toBits t b) imm) else a, ())
  | _, _, .sha256rnds2, (cdgh, abef, wk, ()) =>
    (ofBits v4i32 (Sha256.rounds2 (toBits v4i32 cdgh) (toBits v4i32 abef) (toBits v4i32 wk)), ())
  | _, _, .sha256msg1, (w0123, w4, ()) =>
    (ofBits v4i32 (Sha256.msg1 (toBits v4i32 w0123) (toBits v4i32 w4)), ())
  | _, _, .sha256msg2, (sums, w, ()) =>
    (ofBits v4i32 (Sha256.msg2 (toBits v4i32 sums) (toBits v4i32 w)), ())
  | _, _, .pcmpMask o t, (a, b, ()) => (evalPcmpMask o t a b, ())
  | _, _, .vmovemask t, (a, ()) => (evalVmovemask t a, ())
  | _, _, .splat s v, (a, ()) => (evalSplat s v a, ())
  | _, _, .insertLane v e i, (a, b, ()) => (evalInsertLane v e i a b, ())
  | _, _, .extractLane v e i, (a, ()) => (evalExtractLane v e i a, ())
  | _, _, .perm128 t imm, (a, b, ()) => (evalPerm128 t imm a b, ())
  | _, _, .permd idxTy t, (idx, src, ()) => (evalPermd idxTy t idx src, ())
  | _, _, .fneg t, (a, ()) =>
    (liftFloatUnary (fun {n} x => x ^^^ (1#n <<< (n - 1))) t a, ())
  | _, _, .fabs t, (a, ()) =>
    (liftFloatUnary (fun {n} x => x &&& ~~~(1#n <<< (n - 1))) t a, ())
  | _, _, .fcmp o t _ rfl, (a, b, ()) => (liftFCmp o t a b, ())
  | _, _, .fptoui f n, (a, ()) =>
    match truncToInt (unpackFloat f a) with
    | some z => (BitVec.ofInt n z, ())
    | none => (0#n, ())
  | _, _, .fptosi f n, (a, ()) =>
    match truncToInt (unpackFloat f a) with
    | some z => (BitVec.ofInt n z, ())
    | none => (0#n, ())
  | _, _, .uitofp _ f, (a, ()) =>
    (packFloat f (Float.Model.UnpackedFloat.ofInt f.format a.toNat), ())
  | _, _, .sitofp _ f, (a, ()) =>
    (packFloat f (Float.Model.UnpackedFloat.ofInt f.format a.toInt), ())
  | _, _, .prefetch _, (_, ()) => ()
  | _, _, .declassify _, (a, ()) => (a, ())
  | _, _, .fadd t, _ => ((Val.inhabited t).default, ())
  | _, _, .fsub t, _ => ((Val.inhabited t).default, ())
  | _, _, .fmul t, _ => ((Val.inhabited t).default, ())
  | _, _, .fdiv t, _ => ((Val.inhabited t).default, ())
  | _, _, .ffma t, _ => ((Val.inhabited t).default, ())
  | _, _, .fsqrt t, _ => ((Val.inhabited t).default, ())
  | _, _, .fcvt _ g, _ => (0#(g.width), ())
  | _, _, .vfcvt _ d, _ => ((Val.inhabited d).default, ())

end LeanQbe.T

namespace LeanQbe.T.CT

/-! ## Static Public-Flow Environments, Plans, Fixpoint Inference, and Validator -/
mutual
/-- Structural public-flow annotation tree carrying verified `.group` block-parameter masks. -/
inductive PubPlan : Type
  | leaf
  | seq (k : PubPlan)
  | branch (t e : PubPlan)
  | group (masks : List (List Bool)) (bs : PubPlanB) (k : PubPlan)
  deriving DecidableEq, Repr, Inhabited
/-- Block-list companion of `PubPlan`. -/
inductive PubPlanB : Type
  | nil
  | cons (b : PubPlan) (bs : PubPlanB)
  deriving DecidableEq, Repr, Inhabited
end
/-- Push `ts.length` copies of `b : Bool` onto `env` in `pushTup` order. -/
def pushRepeatedBool : List Ty → Bool → List Bool → List Bool
  | [], _, env => env
  | _ :: ts, b, env => pushRepeatedBool ts b (b :: env)
/-- Push a per-parameter boolean mask `mask` for `ts` onto `env` in `pushTup` order
(missing entries default to `false`). -/
def pushMask : List Ty → List Bool → List Bool → List Bool
  | [], _, env => env
  | _ :: ts, b :: bs, env => pushMask ts bs (b :: env)
  | _ :: ts, [], env => pushMask ts [] (false :: env)

/-- Initial function-entry public-taint environment: all parameters are secret (`false`). -/
def initPubEnv (as : List Ty) : List Bool :=
  pushRepeatedBool as false []

/-- Update position `idx` of a `List Bool` if in bounds. -/
def listSetBool : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: bs, 0, b => b :: bs
  | b0 :: bs, i + 1, b => b0 :: listSetBool bs i b

/-- True iff operand `a` is an immediate constant or a variable marked `true` in `pubEnv`. -/
def isPublicArg (pubEnv : List Bool) {t : Ty} : Arg K t → Bool
  | .imm _ => true
  | .var i =>
    match listGet? pubEnv i with
    | some true => true
    | _ => false

/-- True iff every operand in `args` satisfies `isPublicArg pubEnv`. -/
def arePublicArgs (pubEnv : List Bool) : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | _ :: _, (a, as) => isPublicArg pubEnv a && arePublicArgs pubEnv as

/-- Extract the per-operand public-taint list of a tuple `args`. -/
def argsPubList (pubEnv : List Bool) : {ts : List Ty} → Tup (Arg K) ts → List Bool
  | [], () => []
  | _ :: _, (a, as) => isPublicArg pubEnv a :: argsPubList pubEnv as

/-- Upgrade variable operand `a` to `true` in `pubEnv` (no-op on `.imm`). -/
def markArgPublic (pubEnv : List Bool) {t : Ty} : Arg K t → List Bool
  | .var i => listSetBool pubEnv i true
  | .imm _ => pubEnv

/-- Code-level helper recognizing `OpCode.declassify t`. -/
def matchDeclassifyCode :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg K) sig →
    Option ((t : Ty) × Arg K t × PLift (ts = [t]))
  | _, _, .declassify t, (a, ()) => some ⟨t, a, ⟨rfl⟩⟩
  | _, _, _, _ => none

/-- Pattern helper recognizing `OpCode.declassify t` without 55-way wildcard overlap. -/
def asDeclassifyOp? {ts : List Ty} (op : Op K ts) :
    Option ((t : Ty) × Arg K t × PLift (ts = [t])) :=
  matchDeclassifyCode op.code op.args

/-- Code-level helper recognizing `OpCode.prefetch hint`. -/
def matchPrefetchCode :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg K) sig →
    Option (Arg K i64 × PLift (ts = []))
  | _, _, .prefetch _, (a, ()) => some (a, ⟨rfl⟩)
  | _, _, _, _ => none

/-- Pattern helper recognizing `OpCode.prefetch hint` without 55-way wildcard overlap. -/
def asPrefetchOp? {ts : List Ty} (op : Op K ts) :
    Option (Arg K i64 × PLift (ts = [])) :=
  matchPrefetchCode op.code op.args

/-- Static public-taint transfer function for `.let_ op k`. -/
def stepLetPub (pubEnv : List Bool) {ts : List Ty} (op : Op K ts) : List Bool :=
  match asDeclassifyOp? op with
  | some ⟨_, a, _⟩ => true :: markArgPublic pubEnv a
  | none =>
    match asPrefetchOp? op with
    | some (a, _) => markArgPublic pubEnv a
    | none =>
      if op.code.isDeterministic && arePublicArgs pubEnv op.args then
        pushRepeatedBool ts true pubEnv
      else
        pushRepeatedBool ts false pubEnv

/-- Check that every `true`-masked parameter in `mask` receives a public operand in `args`. -/
def checkJumpArgsPub (pubEnv : List Bool) :
    {ts : List Ty} → Tup (Arg K) ts → List Bool → Bool
  | [], (), _ => true
  | _ :: _, (a, as), b :: bs => (!b || isPublicArg pubEnv a) && checkJumpArgsPub pubEnv as bs
  | _ :: _, (_, as), [] => checkJumpArgsPub pubEnv as []

/-- Extract sequential continuation plan (defaulting `.leaf` to `.leaf`). -/
def PubPlan.seqK : PubPlan → PubPlan
  | .seq k => k
  | _ => .leaf

/-- Extract true-arm plan (defaulting to `.leaf`). -/
def PubPlan.branchT : PubPlan → PubPlan
  | .branch t _ => t
  | _ => .leaf

/-- Build an all-`.leaf` `PubPlanB` matching `sig`. -/
def leafPlanB : List (List Ty) → PubPlanB
  | [] => .nil
  | _ :: sig => .cons .leaf (leafPlanB sig)

/-- Extract `(masks, bsPlan, kPlan)` from `plan` at a `.group (sig := sig)` node. -/
def unpackGroupPlan (sig : List (List Ty)) (plan : PubPlan) :
    List (List Bool) × PubPlanB × PubPlan :=
  match plan with
  | .group masks bsPlan kPlan => (masks, bsPlan, kPlan)
  | _ => (sig.map fun _ => [], leafPlanB sig, .leaf)

/-- Extract false-arm plan (defaulting to `.leaf`). -/
def PubPlan.branchE : PubPlan → PubPlan
  | .branch _ e => e
  | _ => .leaf

mutual
/-- Fast total validator checking that `plan`'s `.group` parameter masks are inductive across all
`.jump` sites in `tf`. -/
def checkPubTFlat (pubEnv : List Bool) (blkPub : List (List Bool)) {rs : List Ty} :
    TFlat rs → PubPlan → Bool
  | .let_ op k, plan => checkPubTFlat (stepLetPub pubEnv op) blkPub k plan.seqK
  | .roAddr _ k, plan | .fnAddr _ k, plan => checkPubTFlat (true :: pubEnv) blkPub k plan.seqK
  | .load _ a k, plan => checkPubTFlat (false :: markArgPublic pubEnv a) blkPub k plan.seqK
  | .store _ a k, plan => checkPubTFlat (markArgPublic pubEnv a) blkPub k plan.seqK
  | .call _ bs _ k _, plan | .callTable _ bs _ _ k, plan =>
    checkPubTFlat (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK
  | .callInd fn bs _ k, plan =>
    checkPubTFlat (pushRepeatedBool bs false (markArgPublic pubEnv fn)) blkPub k plan.seqK
  | .stackalloc _ _ ts body k, plan =>
    checkPubTFlat (false :: pubEnv) [[]] body plan.branchT &&
      checkPubTFlat (pushRepeatedBool ts false pubEnv) blkPub k plan.branchE
  | .jnz c t e, plan =>
    let pubEnv' := markArgPublic pubEnv c
    checkPubTFlat pubEnv' blkPub t plan.branchT && checkPubTFlat pubEnv' blkPub e plan.branchE
  | .jump j args, _ =>
    checkJumpArgsPub pubEnv args ((listGet? blkPub j).getD [])
  | .ret _, _ | .exit _ _, _ | .hlt, _ => true
  | .group (sig := sig) bodies k, plan =>
    match plan with
    | .group masks bsPlan kPlan =>
      if masks.length == sig.length then
        let blkPub' := pushTypes masks blkPub
        checkPubTBlocks pubEnv blkPub' masks bodies bsPlan &&
          checkPubTFlat pubEnv blkPub' k kPlan
      else
        false
    | .leaf =>
      let masks := sig.map fun _ => ([] : List Bool)
      let blkPub' := pushTypes masks blkPub
      checkPubTBlocks pubEnv blkPub' masks bodies (leafPlanB sig) &&
        checkPubTFlat pubEnv blkPub' k .leaf
    | _ => false

/-- Block-list companion of `checkPubTFlat` under explicit `masks`. -/
def checkPubTBlocks (pubEnv : List Bool) (blkPub : List (List Bool)) {rs : List Ty} :
    {sig : List (List Ty)} → List (List Bool) → TBlocks rs sig → PubPlanB → Bool
  | _, masks, .nil, bp => masks.isEmpty && (bp == .nil)
  | _, masks, .cons (ts := ts) b bs, bp =>
    match masks, bp with
    | m :: ms, .cons p ps =>
      checkPubTFlat (pushMask ts m pubEnv) blkPub b p &&
        checkPubTBlocks pubEnv blkPub ms bs ps
    | _, _ => false
end

/-- Pointwise boolean conjunction of two masks. -/
def meetMask : List Bool → List Bool → List Bool
  | b₁ :: bs₁, b₂ :: bs₂ => (b₁ && b₂) :: meetMask bs₁ bs₂
  | _, _ => []

/-- Narrow entry `pos` of `masks` by `argMask`. -/
def narrowMaskAt : List (List Bool) → Nat → List Bool → List (List Bool)
  | [], _, _ => []
  | m :: ms, 0, argMask => meetMask m argMask :: ms
  | m :: ms, pos + 1, argMask => m :: narrowMaskAt ms pos argMask

mutual
/-- Collect jump constraints on a `.group` layer at label-depth `depth` with `numBlocks` blocks,
narrowing `curMasks` whenever a `.jump` targets that `.group`. -/
def refineMasksTFlat (pubEnv : List Bool) (blkPub : List (List Bool))
    (depth numBlocks : Nat) (curMasks : List (List Bool)) {rs : List Ty} :
    TFlat rs → List (List Bool)
  | .let_ op k => refineMasksTFlat (stepLetPub pubEnv op) blkPub depth numBlocks curMasks k
  | .roAddr _ k | .fnAddr _ k => refineMasksTFlat (true :: pubEnv) blkPub depth numBlocks curMasks k
  | .load _ a k =>
    refineMasksTFlat (false :: markArgPublic pubEnv a) blkPub depth numBlocks curMasks k
  | .store _ a k =>
    refineMasksTFlat (markArgPublic pubEnv a) blkPub depth numBlocks curMasks k
  | .call _ bs _ k _ | .callTable _ bs _ _ k =>
    refineMasksTFlat (pushRepeatedBool bs false pubEnv) blkPub depth numBlocks curMasks k
  | .callInd fn bs _ k =>
    refineMasksTFlat (pushRepeatedBool bs false (markArgPublic pubEnv fn))
      blkPub depth numBlocks curMasks k
  | .stackalloc _ _ ts _ k =>
    refineMasksTFlat (pushRepeatedBool ts false pubEnv) blkPub depth numBlocks curMasks k
  | .jnz c t e =>
    let pubEnv' := markArgPublic pubEnv c
    let m₁ := refineMasksTFlat pubEnv' blkPub depth numBlocks curMasks t
    refineMasksTFlat pubEnv' blkPub depth numBlocks m₁ e
  | .jump j args =>
    if depth ≤ j && j < depth + numBlocks then
      let pos := numBlocks - 1 - (j - depth)
      narrowMaskAt curMasks pos (argsPubList pubEnv args)
    else
      curMasks
  | .ret _ | .exit _ _ | .hlt => curMasks
  | .group (sig := sig) bodies k =>
    let innerMasks := sig.map fun ts => ts.map fun _ => false
    let blkPub' := pushTypes innerMasks blkPub
    let depth' := depth + sig.length
    let m₁ := refineMasksTBlocks pubEnv blkPub' depth' numBlocks curMasks innerMasks bodies
    refineMasksTFlat pubEnv blkPub' depth' numBlocks m₁ k

/-- Block-list companion of `refineMasksTFlat`. -/
def refineMasksTBlocks (pubEnv : List Bool) (blkPub : List (List Bool))
    (depth numBlocks : Nat) (curMasks : List (List Bool))
    (blockMasks : List (List Bool)) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List (List Bool)
  | [], .nil => curMasks
  | ts :: _, .cons b bs =>
    let mHead := blockMasks.headD []
    let cur' := refineMasksTFlat (pushMask ts mHead pubEnv) blkPub depth numBlocks curMasks b
    refineMasksTBlocks pubEnv blkPub depth numBlocks cur' blockMasks.tail bs
end

/-- Iterate `.group` parameter-mask narrowing `fuel` rounds from `curMasks`. -/
def solveGroupMasks (pubEnv : List Bool) (blkPub : List (List Bool))
    {rs : List Ty} {sig : List (List Ty)} (bodies : TBlocks rs sig) (k : TFlat rs) :
    Nat → List (List Bool) → List (List Bool)
  | 0, masks => masks
  | fuel + 1, masks =>
    let blkPub' := pushTypes masks blkPub
    let m₁ := refineMasksTFlat pubEnv blkPub' 0 sig.length masks k
    let m₂ := refineMasksTBlocks pubEnv blkPub' 0 sig.length m₁ masks bodies
    if m₂ == masks then masks else solveGroupMasks pubEnv blkPub bodies k fuel m₂

/-- Total number of block parameters in `sig` (upper bound on monotone Lattice height). -/
def countGroupParams : List (List Ty) → Nat
  | [] => 0
  | ts :: rest => ts.length + countGroupParams rest

mutual
/-- Fast O(N) public-flow plan synthesizer with verified fallback to `.leaf` on any uncertified
`.group` mask. Guaranteed to pass `checkPubTFlat` (`inferPublicPlanAux_valid`). -/
def inferPublicPlanAux (pubEnv : List Bool) (blkPub : List (List Bool)) {rs : List Ty} :
    TFlat rs → PubPlan
  | .let_ op k => .seq (inferPublicPlanAux (stepLetPub pubEnv op) blkPub k)
  | .roAddr _ k | .fnAddr _ k => .seq (inferPublicPlanAux (true :: pubEnv) blkPub k)
  | .load _ a k => .seq (inferPublicPlanAux (false :: markArgPublic pubEnv a) blkPub k)
  | .store _ a k => .seq (inferPublicPlanAux (markArgPublic pubEnv a) blkPub k)
  | .call _ bs _ k _ | .callTable _ bs _ _ k =>
    .seq (inferPublicPlanAux (pushRepeatedBool bs false pubEnv) blkPub k)
  | .callInd fn bs _ k =>
    .seq (inferPublicPlanAux (pushRepeatedBool bs false (markArgPublic pubEnv fn)) blkPub k)
  | .stackalloc _ _ ts body k =>
    .branch (inferPublicPlanAux (false :: pubEnv) [[]] body)
      (inferPublicPlanAux (pushRepeatedBool ts false pubEnv) blkPub k)
  | .jnz c t e =>
    let pubEnv' := markArgPublic pubEnv c
    .branch (inferPublicPlanAux pubEnv' blkPub t) (inferPublicPlanAux pubEnv' blkPub e)
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => .leaf
  | .group (sig := sig) bodies k =>
    let initMasks := sig.map fun ts => ts.map fun _ => true
    let masks := solveGroupMasks pubEnv blkPub bodies k (countGroupParams sig + 1) initMasks
    if masks.length == sig.length then
      let blkPub' := pushTypes masks blkPub
      let bsPlan := inferPublicPlanBlocks pubEnv blkPub' masks bodies
      let kPlan := inferPublicPlanAux pubEnv blkPub' k
      if checkPubTBlocks pubEnv blkPub' masks bodies bsPlan &&
          checkPubTFlat pubEnv blkPub' k kPlan then
        .group masks bsPlan kPlan
      else
        .leaf
    else
      .leaf

/-- Block-list companion of `inferPublicPlanAux`. -/
def inferPublicPlanBlocks (pubEnv : List Bool) (blkPub : List (List Bool)) {rs : List Ty} :
    {sig : List (List Ty)} → List (List Bool) → TBlocks rs sig → PubPlanB
  | [], _, .nil => .nil
  | ts :: _, m :: ms, .cons b bs =>
    .cons (inferPublicPlanAux (pushMask ts m pubEnv) blkPub b)
      (inferPublicPlanBlocks pubEnv blkPub ms bs)
  | ts :: _, [], .cons b bs =>
    .cons (inferPublicPlanAux (pushMask ts [] pubEnv) blkPub b)
      (inferPublicPlanBlocks pubEnv blkPub [] bs)
end

/-- Infer a validated `PubPlan` for a closed `TFlat` body with parameter signature `as`. -/
def inferPublicPlan (as : List Ty) {rs : List Ty} (tf : TFlat rs) : PubPlan :=
  inferPublicPlanAux (initPubEnv as) [] tf

/-- Collect the list of per-return-operand public flags across all syntactic `.ret` sites of `tf`
(intersected bitwise when multiple `.ret` sites exist). -/
def publicReturnMaskAux (pubEnv : List Bool) (blkPub : List (List Bool)) {rs : List Ty} :
    TFlat rs → PubPlan → Option (List Bool)
  | .let_ op k, plan => publicReturnMaskAux (stepLetPub pubEnv op) blkPub k plan.seqK
  | .roAddr _ k, plan | .fnAddr _ k, plan => publicReturnMaskAux (true :: pubEnv) blkPub k plan.seqK
  | .load _ a k, plan => publicReturnMaskAux (false :: markArgPublic pubEnv a) blkPub k plan.seqK
  | .store _ a k, plan => publicReturnMaskAux (markArgPublic pubEnv a) blkPub k plan.seqK
  | .call _ bs _ k _, plan | .callTable _ bs _ _ k, plan =>
    publicReturnMaskAux (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK
  | .callInd fn bs _ k, plan =>
    publicReturnMaskAux (pushRepeatedBool bs false (markArgPublic pubEnv fn)) blkPub k plan.seqK
  | .stackalloc _ _ ts body k, plan =>
    match publicReturnMaskAux (false :: pubEnv) [[]] body plan.branchT,
          publicReturnMaskAux (pushRepeatedBool ts false pubEnv) blkPub k plan.branchE with
    | some m₁, some m₂ => some (meetMask m₁ m₂)
    | some m₁, none => some m₁
    | none, some m₂ => some m₂
    | none, none => none
  | .jnz c t e, plan =>
    let pubEnv' := markArgPublic pubEnv c
    match publicReturnMaskAux pubEnv' blkPub t plan.branchT,
          publicReturnMaskAux pubEnv' blkPub e plan.branchE with
    | some m₁, some m₂ => some (meetMask m₁ m₂)
    | some m₁, none => some m₁
    | none, some m₂ => some m₂
    | none, none => none
  | .ret vs, _ => some (argsPubList pubEnv vs)
  | .jump _ _, _ | .exit _ _, _ | .hlt, _ => none
  | .group (sig := sig) bodies k, plan =>
    let grp := unpackGroupPlan sig plan
    let blkPub' := pushTypes grp.1 blkPub
    match publicReturnMaskBlocks pubEnv blkPub' grp.1 bodies grp.2.1,
          publicReturnMaskAux pubEnv blkPub' k grp.2.2 with
    | some m₁, some m₂ => some (meetMask m₁ m₂)
    | some m₁, none => some m₁
    | none, some m₂ => some m₂
    | none, none => none
where
  publicReturnMaskBlocks (pubEnv : List Bool) (blkPub : List (List Bool)) :
      {sig : List (List Ty)} → List (List Bool) → TBlocks rs sig → PubPlanB → Option (List Bool)
    | _, _, .nil, _ => none
    | _, ms, .cons (ts := ts) b bs, bp =>
      let mHead := ms.headD []
      let bpHead := match bp with | .cons x _ => x | .nil => .leaf
      let bpTail := match bp with | .cons _ xs => xs | .nil => .nil
      match publicReturnMaskAux (pushMask ts mHead pubEnv) blkPub b bpHead,
            publicReturnMaskBlocks pubEnv blkPub ms.tail bs bpTail with
      | some m₁, some m₂ => some (meetMask m₁ m₂)
      | some m₁, none => some m₁
      | none, some m₂ => some m₂
      | none, none => none

/-- Static per-return-value public-taint mask for `f : Func as rs`. -/
def publicReturnMask {as rs : List Ty} (f : Func as rs) : List Bool :=
  let tf := reifyFunc f
  let plan := inferPublicPlan as tf
  (publicReturnMaskAux (initPubEnv as) [] tf plan).getD (rs.map fun _ => false)

/-! ## Trace-Reconstructed Public Value Environments (`PubValEnv`) & `TraceRecon` -/

/-- Partial runtime value stack reconstructed purely from `LeakTrace`:
`some ⟨t, v⟩` at statically-public slots, `none` at secret slots. -/
abbrev PubValEnv := List (Option ((t : Ty) × Val t))

/-- Push `ts.length` unknown (`none`) entries onto `pv` in `pushTup` order. -/
def pushNonePubVals : List Ty → PubValEnv → PubValEnv
  | [], pv => pv
  | _ :: ts, pv => pushNonePubVals ts (none :: pv)

/-- Push a known value tuple `xs : Tup Val ts` (`some ⟨t, x⟩`) onto `pv` in `pushTup` order. -/
def pushSomePubVals : {ts : List Ty} → Tup Val ts → PubValEnv → PubValEnv
  | [], (), pv => pv
  | t :: _, (x, xs), pv => pushSomePubVals xs (some ⟨t, x⟩ :: pv)

/-- Initial function-entry `PubValEnv`: all parameters are `none` (`0` secret dependence). -/
def initPubValEnv (as : List Ty) : PubValEnv :=
  pushNonePubVals as []

/-- Update position `idx` of `pv : PubValEnv` if in bounds. -/
def listSetPubVal : PubValEnv → Nat → Option ((t : Ty) × Val t) → PubValEnv
  | [], _, _ => []
  | _ :: pvs, 0, o => o :: pvs
  | o0 :: pvs, i + 1, o => o0 :: listSetPubVal pvs i o

/-- Look up a typed public value at de Bruijn index `idx` in `pv`. -/
def lookupPubV (pv : PubValEnv) (t : Ty) (idx : Nat) : Option (Val t) :=
  match listGet? pv idx with
  | some (some ⟨t', v⟩) => castTy t' t v
  | _ => none

/-- Evaluate an operand `a : Arg K t` using only statically-public values in `pv`. -/
def evalPubArg (pv : PubValEnv) {t : Ty} : Arg K t → Option (Val t)
  | .imm c => some c
  | .var i => lookupPubV pv t i

/-- Evaluate a tuple of operands using only statically-public values in `pv`. -/
def evalPubArgs (pv : PubValEnv) : {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match evalPubArg pv a, evalPubArgs pv as with
    | some v, some vs => some (v, vs)
    | _, _ => none

/-- Flow-sensitively record known value `v : Val t` for operand `a` in `pv`. -/
def markArgPubVal (pv : PubValEnv) {t : Ty} (a : Arg K t) (v : Val t) : PubValEnv :=
  match a with
  | .var i => listSetPubVal pv i (some ⟨t, v⟩)
  | .imm _ => pv

/-- Flatten a typed value tuple `Tup Val ts` into a chronological list of sigma pairs. -/
def tupToSigmaList : {ts : List Ty} → Tup Val ts → List ((t : Ty) × Val t)
  | [], () => []
  | t :: _, (x, xs) => ⟨t, x⟩ :: tupToSigmaList xs

/-- Push `.jump` argument values onto `acc` according to the target block's `mask`. -/
def pushJumpPubVals (pvJump : PubValEnv) :
    {ts : List Ty} → Tup (Arg K) ts → List Bool → PubValEnv → PubValEnv
  | [], (), _, acc => acc
  | t :: _, (a, as), true :: bs, acc =>
    let entry := (evalPubArg pvJump a).map fun v => (⟨t, v⟩ : (u : Ty) × Val u)
    pushJumpPubVals pvJump as bs (entry :: acc)
  | _ :: _, (_, as), false :: bs, acc =>
    pushJumpPubVals pvJump as bs (none :: acc)
  | _ :: _, (_, as), [], acc =>
    pushJumpPubVals pvJump as [] (none :: acc)

/-- Collect the concrete values of all `true`-masked `.jump` block arguments from `pvJump`. -/
def collectMaskedJumpVals (pvJump : PubValEnv) :
    {ts : List Ty} → Tup (Arg K) ts → List Bool → List ((t : Ty) × Val t)
  | [], (), _ => []
  | t :: _, (a, as), true :: bs =>
    match evalPubArg pvJump a with
    | some v => ⟨t, v⟩ :: collectMaskedJumpVals pvJump as bs
    | none => collectMaskedJumpVals pvJump as bs
  | _ :: _, (_, as), false :: bs => collectMaskedJumpVals pvJump as bs
  | _ :: _, (_, _), [] => []

/-- Evaluate all statically-public return operands in `vsRet` from `pv` (`none` for secrets). -/
def evalPublicRetArgs (pubEnv : List Bool) (pv : PubValEnv) :
    {rs : List Ty} → Tup (Arg K) rs → List (Option ((t : Ty) × Val t))
  | [], () => []
  | t :: _, (a, as) =>
    let head :=
      if isPublicArg pubEnv a then
        (evalPubArg pv a).map fun v => (⟨t, v⟩ : (u : Ty) × Val u)
      else
        none
    head :: evalPublicRetArgs pubEnv pv as

/-- Runtime counterpart of `evalPublicRetArgs`: keeps `some ⟨t, a.val⟩` at `isPublicArg` slots and
erases secret slots to `none`. -/
def maskRuntimeRets (pubEnv : List Bool) :
    {rs : List Ty} → Tup (Arg K) rs → Tup Val rs → List (Option ((t : Ty) × Val t))
  | [], (), () => []
  | t :: _, (a, as), (v, vs) =>
    (if isPublicArg pubEnv a then some ⟨t, v⟩ else none) :: maskRuntimeRets pubEnv as vs

/-- Deterministic single-step `.let_` trace consumer and `PubValEnv` updater. -/
def stepLetRecon (prof : DoitProfile) (pubEnv : List Bool) (pv : PubValEnv)
    {ts : List Ty} (op : Op K ts) (Δ_src : LeakTrace) :
    Option (PubValEnv × List ((t : Ty) × Val t) × LeakTrace × LeakTrace) :=
  match asDeclassifyOp? op with
  | some ⟨t, a, _⟩ =>
    match Δ_src with
    | ev :: rest =>
      match LeakEvent.decodePublicVal? t ev with
      | some v => some (some ⟨t, v⟩ :: markArgPubVal pv a v, [⟨t, v⟩], [ev], rest)
      | none => none
    | [] => none
  | none =>
    match asPrefetchOp? op with
    | some (a, _) =>
      match Δ_src with
      | .prefetch addr :: rest =>
        some (markArgPubVal pv a addr, [], [.prefetch addr], rest)
      | _ => none
    | none =>
      let splitEv : Option (LeakTrace × LeakTrace) :=
        if op.code.isZeroLeak prof then
          some ([], Δ_src)
        else
          match Δ_src with
          | ev :: rest => some ([ev], rest)
          | [] => none
      match splitEv with
      | none => none
      | some (evs, rest) =>
        if op.code.isDeterministic && arePublicArgs pubEnv op.args then
          match evalPubArgs pv op.args with
          | some argsVal =>
            let res := op.code.evalDet argsVal
            some (pushSomePubVals res pv, tupToSigmaList res, evs, rest)
          | none => none
        else
          some (pushNonePubVals ts pv, [], evs, rest)

/-- First-order syntax environment for enclosing `.group` blocks (strictly positive data). -/
structure GroupLayer (rs : List Ty) where
  sig : List (List Ty)
  bodies : TBlocks rs sig
  plans : PubPlanB
  masks : List (List Bool)
  pubEnvAmb : List Bool
  blkPubAmb : List (List Bool)
  pvAmb : PubValEnv
/-- Stack of enclosing `.group` / `.stackalloc` continuation layers. -/
inductive BlockSyntaxEnv (rs : List Ty) : Type
  | nil
  | cons (layer : GroupLayer rs) (rest : BlockSyntaxEnv rs)
  | done (ts : List Ty) (k : TFlat rs) (kPlan : PubPlan)
      (pubEnvAmb : List Bool) (blkPubAmb : List (List Bool))
      (pvAmb : PubValEnv) (benvAmb : BlockSyntaxEnv rs)
/-- Index the `pos`-th block (`0`-based from front) of a `TBlocks rs sig` alongside its `PubPlanB`
and mask list, checking that its parameter signature equals `ts`. -/
def getBlockAtPos? {rs : List Ty} (ts : List Ty) :
    {sig : List (List Ty)} → Nat → TBlocks rs sig → PubPlanB → List (List Bool) →
    Option (TFlat rs × PubPlan × List Bool)
  | _, _, .nil, _, _ => none
  | _, pos, .cons (ts := ts₀) b bs, bp, ms =>
    match pos with
    | 0 =>
      match listTyDecEq ts₀ ts with
      | isTrue _ =>
        let pHead := match bp with | .cons p _ => p | .nil => .leaf
        some (b, pHead, ms.headD [])
      | isFalse _ => none
    | pos + 1 =>
      let bpTail := match bp with | .cons _ ps => ps | .nil => .nil
      getBlockAtPos? ts pos bs bpTail ms.tail

/-- Resolve de Bruijn label `j` of signature `ts` in `benv : BlockSyntaxEnv rs`. -/
def resolveJumpLabel {rs : List Ty} (ts : List Ty) :
    BlockSyntaxEnv rs → Nat →
    Option (TFlat rs × PubPlan × List Bool × List Bool × List (List Bool) ×
      PubValEnv × BlockSyntaxEnv rs)
  | .nil, _ => none
  | .done ts₀ k kPlan pubAmb blkPubAmb pvAmb benvAmb, j =>
    match j with
    | 0 =>
      match listTyDecEq ts₀ ts with
      | isTrue _ => some (k, kPlan, [], pubAmb, blkPubAmb, pvAmb, benvAmb)
      | isFalse _ => none
    | _ + 1 => none
  | .cons layer rest, j =>
    if j < layer.sig.length then
      let pos := layer.sig.length - 1 - j
      match getBlockAtPos? ts pos layer.bodies layer.plans layer.masks with
      | some (body, bPlan, bMask) =>
        let blkPubAtGroup := pushTypes layer.masks layer.blkPubAmb
        some (body, bPlan, bMask, layer.pubEnvAmb, blkPubAtGroup, layer.pvAmb, .cons layer rest)
      | none => none
    else
      resolveJumpLabel ts rest (j - layer.sig.length)

/-- Output of whole-execution public-value trace reconstruction:
* `ssaLog`: chronological sequence of all statically-public SSA values bound during execution.
* `retVals`: `some ⟨t, v⟩` for each statically-public return operand (`[]` on abnormal `.exit`). -/
structure ReconOut where
  ssaLog : List ((t : Ty) × Val t)
  retVals : List (Option ((t : Ty) × Val t))

/-- Inductive trace-driven public-value reconstruction relation: given ONLY static AST `(tf, plan)`
and the emitted `LeakTrace` `Δ_src` (zero access to secret inputs or memory), deterministically
reconstructs every statically-public SSA variable and return value (`TraceRecon.unique`). -/
inductive TraceRecon (prof : DoitProfile) {rs : List Ty} :
    List Bool → List (List Bool) → TFlat rs → PubPlan → PubValEnv → BlockSyntaxEnv rs →
    LeakTrace → ReconOut → Prop
  | let_ {pubEnv blkPub} {ts : List Ty} {op : Op K ts} {k : TFlat rs} {plan : PubPlan}
      {pv pv' : PubValEnv} {benv} {Δ_src evs rest : LeakTrace}
      {bound : List ((t : Ty) × Val t)} {out : ReconOut} :
      stepLetRecon prof pubEnv pv op Δ_src = some (pv', bound, evs, rest) →
      TraceRecon prof (stepLetPub pubEnv op) blkPub k plan.seqK pv' benv rest out →
      TraceRecon prof pubEnv blkPub (.let_ op k) plan pv benv Δ_src
        ⟨bound ++ out.ssaLog, out.retVals⟩
  | load {pubEnv blkPub} {t : Ty} {a : Arg K i64} {k : TFlat rs} {plan : PubPlan}
      {pv : PubValEnv} {benv} {addr : BitVec 64} {rest : LeakTrace} {out : ReconOut} :
      TraceRecon prof (false :: markArgPublic pubEnv a) blkPub k plan.seqK
        (none :: markArgPubVal pv a addr) benv rest out →
      TraceRecon prof pubEnv blkPub (.load t a k) plan pv benv (.load t addr :: rest) out
  | store {pubEnv blkPub} {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs}
      {plan : PubPlan} {pv : PubValEnv} {benv} {addr : BitVec 64} {rest : LeakTrace}
      {out : ReconOut} :
      TraceRecon prof (markArgPublic pubEnv a) blkPub k plan.seqK
        (markArgPubVal pv a addr) benv rest out →
      TraceRecon prof pubEnv blkPub (.store v a k) plan pv benv (.store t addr :: rest) out
  | callRet {pubEnv blkPub} {f : Sym} {as : List Ty} {bs : List Ty} {hint : InlineHint}
      {args : Tup (Arg K) as}
      {k : TFlat rs} {plan : PubPlan} {pv : PubValEnv} {benv}
      {afterCall Δ_cal Δ_k : LeakTrace} {out : ReconOut} :
      splitAtMatchingRet 0 afterCall = some (Δ_cal, Δ_k) →
      TraceRecon prof (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK
        (pushNonePubVals bs pv) benv Δ_k out →
      TraceRecon prof pubEnv blkPub (.call f bs (hint := hint) args k) plan pv benv
        (.call f :: afterCall) out
  | callExit {pubEnv blkPub} {f : Sym} {as : List Ty} {bs : List Ty} {hint : InlineHint}
      {args : Tup (Arg K) as}
      {k : TFlat rs} {plan : PubPlan} {pv : PubValEnv} {benv} {afterCall : LeakTrace} :
      splitAtMatchingRet 0 afterCall = none →
      TraceRecon prof pubEnv blkPub (.call f bs (hint := hint) args k) plan pv benv
        (.call f :: afterCall) ⟨[], []⟩
  | callTableRet {pubEnv blkPub tbl f as bs} {idx : Arg K i32} {idxVal : BitVec 32}
      {args : Tup (Arg K) as} {k plan pv benv afterCall Δ_cal Δ_k out} :
      splitAtMatchingRet 0 afterCall = some (Δ_cal, Δ_k) →
      TraceRecon prof (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK
        (pushNonePubVals bs pv) benv Δ_k out →
      TraceRecon prof pubEnv blkPub (.callTable tbl bs idx args k) plan pv benv
        (.callTable tbl.name idxVal :: .call f :: afterCall) out
  | callTableExit {pubEnv blkPub tbl f as bs} {idx : Arg K i32} {idxVal : BitVec 32}
      {args : Tup (Arg K) as} {k plan pv benv afterCall} :
      splitAtMatchingRet 0 afterCall = none →
      TraceRecon prof pubEnv blkPub (.callTable tbl bs idx args k) plan pv benv
        (.callTable tbl.name idxVal :: .call f :: afterCall) ⟨[], []⟩
  | stackalloc {pubEnv blkPub} {size align : Nat} {ts : List Ty} {body k : TFlat rs}
      {plan : PubPlan} {pv : PubValEnv} {benv} {Δ_src : LeakTrace} {out : ReconOut} :
      TraceRecon prof (false :: pubEnv) [[]] body plan.branchT (none :: pv)
        (.done ts k plan.branchE pubEnv blkPub pv benv) Δ_src out →
      TraceRecon prof pubEnv blkPub (.stackalloc size align ts body k) plan pv benv Δ_src out
  | jnzTrue {pubEnv blkPub} {c : Arg K .bool} {t e : TFlat rs} {plan : PubPlan}
      {pv : PubValEnv} {benv} {rest : LeakTrace} {out : ReconOut} :
      TraceRecon prof (markArgPublic pubEnv c) blkPub t plan.branchT
        (markArgPubVal pv c true) benv rest out →
      TraceRecon prof pubEnv blkPub (.jnz c t e) plan pv benv (.branch true :: rest) out
  | jnzFalse {pubEnv blkPub} {c : Arg K .bool} {t e : TFlat rs} {plan : PubPlan}
      {pv : PubValEnv} {benv} {rest : LeakTrace} {out : ReconOut} :
      TraceRecon prof (markArgPublic pubEnv c) blkPub e plan.branchE
        (markArgPubVal pv c false) benv rest out →
      TraceRecon prof pubEnv blkPub (.jnz c t e) plan pv benv (.branch false :: rest) out
  | jump {pubEnv blkPub} {ts : List Ty} {j : Nat} {args : Tup (Arg K) ts} {plan : PubPlan}
      {pv : PubValEnv} {benv} {Δ_src : LeakTrace}
      {body : TFlat rs} {bPlan : PubPlan} {bMask pubEnvAmb : List Bool}
      {blkPubGrp : List (List Bool)} {pvAmb : PubValEnv} {benvGrp : BlockSyntaxEnv rs}
      {out : ReconOut} :
      resolveJumpLabel ts benv j =
        some (body, bPlan, bMask, pubEnvAmb, blkPubGrp, pvAmb, benvGrp) →
      TraceRecon prof (pushMask ts bMask pubEnvAmb) blkPubGrp body bPlan
        (pushJumpPubVals pv args bMask pvAmb) benvGrp Δ_src out →
      TraceRecon prof pubEnv blkPub (.jump j args) plan pv benv Δ_src
        ⟨collectMaskedJumpVals pv args bMask ++ out.ssaLog, out.retVals⟩
  | ret {pubEnv blkPub} {vs : Tup (Arg K) rs} {plan : PubPlan} {pv : PubValEnv} {benv} :
      TraceRecon prof pubEnv blkPub (.ret vs) plan pv benv [.retFn]
        ⟨[], evalPublicRetArgs pubEnv pv vs⟩
  | exit {pubEnv blkPub} {f : Sym} {as : List Ty} {args : Tup (Arg K) as}
      {plan : PubPlan} {pv : PubValEnv} {benv} :
      TraceRecon prof pubEnv blkPub (.exit f args) plan pv benv [.exitFn f] ⟨[], []⟩
  | group {pubEnv blkPub} {sig : List (List Ty)} {bodies : TBlocks rs sig} {k : TFlat rs}
      {plan : PubPlan} {pv : PubValEnv} {benv} {Δ_src : LeakTrace} {out : ReconOut} :
      TraceRecon prof pubEnv (pushTypes (unpackGroupPlan sig plan).1 blkPub) k
        (unpackGroupPlan sig plan).2.2 pv
        (.cons ⟨sig, bodies, (unpackGroupPlan sig plan).2.1, (unpackGroupPlan sig plan).1,
          pubEnv, blkPub, pv⟩ benv) Δ_src out →
      TraceRecon prof pubEnv blkPub (.group bodies k) plan pv benv Δ_src out

/-- Invariant linking static public mask `pubEnv`, trace-reconstructed `pv : PubValEnv`, and
runtime stack `vs`: every `true` entry in `pubEnv` holds `some e` in `pv` equal to `e` in `vs`. -/
inductive EnvMatchesPub : List Bool → PubValEnv → List ((t : Ty) × Val t) → Prop
  | nil : EnvMatchesPub [] [] []
  | consTrue {e : (t : Ty) × Val t} {bs : List Bool} {pvs : PubValEnv}
      {vss : List ((t : Ty) × Val t)} :
      EnvMatchesPub bs pvs vss →
      EnvMatchesPub (true :: bs) (some e :: pvs) (e :: vss)
  | consFalse {o : Option ((t : Ty) × Val t)} {e : (t : Ty) × Val t}
      {bs : List Bool} {pvs : PubValEnv} {vss : List ((t : Ty) × Val t)} :
      EnvMatchesPub bs pvs vss →
      EnvMatchesPub (false :: bs) (o :: pvs) (e :: vss)

/-- Compile-time trace decoder extracting all statically-public SSA values and return values of `f`
purely from `Δ_src : LeakTrace` (`<= std3`). -/
noncomputable def reconstructPublic (prof : DoitProfile) {as rs : List Ty}
    (f : Func as rs) (Δ_src : LeakTrace) : ReconOut :=
  let tf := reifyFunc f
  let plan := inferPublicPlan as tf
  open Classical in
  if h : ∃ out, TraceRecon prof (initPubEnv as) [] tf plan (initPubValEnv as) .nil Δ_src out then
    Classical.choose h
  else
    ⟨[], []⟩

/-- Mask a concrete return tuple `Tup Val rs` by a static `List Bool` mask (`some ⟨t, v⟩` where
`true`, `none` where `false`). -/
def maskReturnTuple : List Bool → {rs : List Ty} → Tup Val rs → List (Option ((t : Ty) × Val t))
  | b :: bs, t :: _, (v, vs) =>
    (if b then some ⟨t, v⟩ else none) :: maskReturnTuple bs vs
  | [], _ :: _, (_, vs) => none :: maskReturnTuple [] vs
  | _, [], () => []

/-- Project an `Option`-tagged return list down to a static `List Bool` sub-mask. -/
def projectRetList :
    List Bool → List (Option ((t : Ty) × Val t)) → List (Option ((t : Ty) × Val t))
  | b :: bs, o :: os => (if b then o else none) :: projectRetList bs os
  | [], _ :: os => none :: projectRetList [] os
  | _, [] => []

/-- Convert a label tuple `Tup L sig` into a sigma-tagged list in `sig` order. -/
def tupToListL {L : List Ty → Type} :
    {sig : List (List Ty)} → Tup L sig → List ((ts : List Ty) × L ts)
  | [], () => []
  | ts :: _, (J, Js) => ⟨ts, J⟩ :: tupToListL Js

/-- Look up the `pos`-th label (`0`-based in `sig` order) in `Js`, cast to `ts`. -/
def lookupTupListL {L : List Ty → Type} {sig : List (List Ty)}
    (Js : Tup L sig) (pos : Nat) (ts : List Ty) : Option (L ts) :=
  match listGet? (tupToListL Js) pos with
  | some ⟨ts', l⟩ => castListTy ts' ts l
  | none => none

/-- Generic `.group` label-environment simulation invariant parameterized by per-block transfer
obligation `BlockOblig`, shared between `PublicFlow.sound` and `OptPublic` simulation. -/
inductive GroupLabelInv {rs : List Ty}
    (BlockOblig : List Bool → List (List Bool) → TFlat rs → PubPlan → PubValEnv →
      BlockSyntaxEnv rs → LeakTrace → (LeakTrace → Prop) → Prop) :
    BlockSyntaxEnv rs → List (List Bool) →
    List ((ts : List Ty) × ContG LeakTrace ts) →
    List ((ts : List Ty) × ContG LeakTrace ts) → Prop
  | nil : GroupLabelInv BlockOblig .nil [] [] []
  | layer {sig : List (List Ty)} {bodies : TBlocks rs sig} {bsPlan : PubPlanB}
      {masks : List (List Bool)} {pubAmb : List Bool} {blkPubAmb : List (List Bool)}
      {pvAmb : PubValEnv} {vsAmb : List ((t : Ty) × Val t)}
      {benvRest : BlockSyntaxEnv rs}
      {ls₁Rest ls₂Rest : List ((ts : List Ty) × ContG LeakTrace ts)}
      {Js₁ Js₂ : Tup (ContG LeakTrace) sig} :
      masks.length = sig.length →
      checkPubTBlocks pubAmb (pushTypes masks blkPubAmb) masks bodies bsPlan = true →
      EnvMatchesPub pubAmb pvAmb vsAmb →
      (∀ (pos : Nat) {ts : List Ty} {J₁ J₂ : ContG LeakTrace ts}
         {body : TFlat rs} {bPlan : PubPlan} {bMask : List Bool},
        lookupTupListL Js₁ pos ts = some J₁ →
        lookupTupListL Js₂ pos ts = some J₂ →
        getBlockAtPos? ts pos bodies bsPlan masks = some (body, bPlan, bMask) →
        ∀ (xs : Tup Val ts) (m' : Mem 64) (tr_src : LeakTrace),
          J₁ xs m' tr_src →
          ∀ (pvIn : PubValEnv),
            EnvMatchesPub (pushMask ts bMask pubAmb) pvIn (pushTup xs vsAmb) →
            BlockOblig (pushMask ts bMask pubAmb) (pushTypes masks blkPubAmb)
              body bPlan pvIn
              (.cons ⟨sig, bodies, bsPlan, masks, pubAmb, blkPubAmb, pvAmb⟩ benvRest)
              tr_src (J₂ xs m')) →
      GroupLabelInv BlockOblig benvRest blkPubAmb ls₁Rest ls₂Rest →
      GroupLabelInv BlockOblig
        (.cons ⟨sig, bodies, bsPlan, masks, pubAmb, blkPubAmb, pvAmb⟩ benvRest)
        (pushTypes masks blkPubAmb) (pushTup Js₁ ls₁Rest) (pushTup Js₂ ls₂Rest)
  | done {ts : List Ty} {k : TFlat rs} {kPlan : PubPlan}
      {pubAmb : List Bool} {blkPubAmb : List (List Bool)}
      {pvAmb : PubValEnv} {vsAmb : List ((t : Ty) × Val t)}
      {benvAmb : BlockSyntaxEnv rs} {done₁ done₂ : ContG LeakTrace ts} :
      EnvMatchesPub pubAmb pvAmb vsAmb →
      (∀ (xs : Tup Val ts) (m' : Mem 64) (tr_src : LeakTrace),
        done₁ xs m' tr_src →
        ∀ (pvIn : PubValEnv),
          EnvMatchesPub (pushMask ts [] pubAmb) pvIn (pushTup xs vsAmb) →
          BlockOblig (pushMask ts [] pubAmb) blkPubAmb k kPlan pvIn benvAmb
            tr_src (done₂ xs m')) →
      GroupLabelInv BlockOblig (.done ts k kPlan pubAmb blkPubAmb pvAmb benvAmb)
        [[]] [⟨ts, done₁⟩] [⟨ts, done₂⟩]
/-- Construct source `.group` continuation tuple `Js₁` from target `Js₂` under `BlockOblig`. -/
def buildGroupJs₁ {rs : List Ty}
    (BlockOblig : List Bool → List (List Bool) → TFlat rs → PubPlan → PubValEnv →
      BlockSyntaxEnv rs → LeakTrace → (LeakTrace → Prop) → Prop)
    (pubAmb : List Bool) (blkPubGrp : List (List Bool))
    (vsAmb : List ((t : Ty) × Val t)) (benvGrp : BlockSyntaxEnv rs) :
    {sig : List (List Ty)} → TBlocks rs sig → PubPlanB → List (List Bool) →
    Tup (ContG LeakTrace) sig → Tup (ContG LeakTrace) sig
  | _, .nil, _, _, () => ()
  | _, .cons (ts := ts) body bs, bp, ms, (J₂, Js₂) =>
    let bPlan := match bp with | .cons p _ => p | .nil => .leaf
    let bpTail := match bp with | .cons _ ps => ps | .nil => .nil
    let bMask := ms.headD []
    let J₁ : ContG LeakTrace ts := fun xs m' tr_src =>
      ∀ (pvIn : PubValEnv),
        EnvMatchesPub (pushMask ts bMask pubAmb) pvIn (pushTup xs vsAmb) →
        BlockOblig (pushMask ts bMask pubAmb) blkPubGrp body bPlan pvIn benvGrp tr_src (J₂ xs m')
    (J₁, buildGroupJs₁ BlockOblig pubAmb blkPubGrp vsAmb benvGrp bs bpTail ms.tail Js₂)

/-! ## Generic `TFlat` Node Measure, Multi-Binder Range Occurrence, and Binder Collapsing -/

mutual
def nodeCountTFlat {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    nodeCountTFlat k + 1
  | .stackalloc _ _ _ body k => nodeCountTFlat body + nodeCountTFlat k + 1
  | .jnz _ t e => nodeCountTFlat t + nodeCountTFlat e + 1
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 1
  | .group bs k => nodeCountTBlocks bs + nodeCountTFlat k + 1

def nodeCountTBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => nodeCountTFlat b + nodeCountTBlocks bs + 1
end

def noVarRangeArg (d count : Nat) {t : Ty} : Arg K t → Bool
  | .imm _ => true
  | .var i => decide (i < d ∨ d + count ≤ i)

def noVarRangeArgs (d count : Nat) : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | _ :: _, (a, as) => noVarRangeArg d count a && noVarRangeArgs d count as

mutual
def noVarRangeTFlat (d count : Nat) {rs : List Ty} : TFlat rs → Bool
  | .let_ (ts := ts) op k =>
    noVarRangeArgs d count op.args && noVarRangeTFlat (d + ts.length) count k
  | .roAddr _ k | .fnAddr _ k => noVarRangeTFlat (d + 1) count k
  | .load _ a k => noVarRangeArg d count a && noVarRangeTFlat (d + 1) count k
  | .store v a k =>
    noVarRangeArg d count v && noVarRangeArg d count a && noVarRangeTFlat d count k
  | .call _ bs args k _ =>
    noVarRangeArgs d count args && noVarRangeTFlat (d + bs.length) count k
  | .callTable _ bs idx args k =>
    noVarRangeArg d count idx && noVarRangeArgs d count args &&
      noVarRangeTFlat (d + bs.length) count k
  | .callInd fn bs args k =>
    noVarRangeArg d count fn && noVarRangeArgs d count args &&
      noVarRangeTFlat (d + bs.length) count k
  | .stackalloc _ _ ts body k =>
    noVarRangeTFlat (d + 1) count body && noVarRangeTFlat (d + ts.length) count k
  | .jnz c t e =>
    noVarRangeArg d count c && noVarRangeTFlat d count t && noVarRangeTFlat d count e
  | .jump _ args => noVarRangeArgs d count args
  | .ret vs => noVarRangeArgs d count vs
  | .exit _ args => noVarRangeArgs d count args
  | .hlt => true
  | .group bs k => noVarRangeTBlocks d count bs && noVarRangeTFlat d count k

def noVarRangeTBlocks (d count : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs =>
    noVarRangeTFlat (d + ts.length) count b && noVarRangeTBlocks d count bs
end

def collapseArg (d count : Nat) {t : Ty} : Arg K t → Arg K t
  | .imm v => .imm v
  | .var i => .var (if i < d then i else i - count)

def collapseArgs (d count : Nat) : {ts : List Ty} → Tup (Arg K) ts → Tup (Arg K) ts
  | [], () => ()
  | _ :: _, (a, as) => (collapseArg d count a, collapseArgs d count as)

mutual
def collapseTFlat (d count : Nat) {rs : List Ty} : TFlat rs → TFlat rs
  | .let_ (ts := ts) ⟨code, args⟩ k =>
    .let_ ⟨code, collapseArgs d count args⟩ (collapseTFlat (d + ts.length) count k)
  | .roAddr sym k => .roAddr sym (collapseTFlat (d + 1) count k)
  | .fnAddr sym k => .fnAddr sym (collapseTFlat (d + 1) count k)
  | .load t a k => .load t (collapseArg d count a) (collapseTFlat (d + 1) count k)
  | .store v a k =>
    .store (collapseArg d count v) (collapseArg d count a) (collapseTFlat d count k)
  | .call f bs (hint := h) args k =>
    .call f bs (hint := h) (collapseArgs d count args) (collapseTFlat (d + bs.length) count k)
  | .callTable tbl bs idx args k =>
    .callTable tbl bs (collapseArg d count idx) (collapseArgs d count args)
      (collapseTFlat (d + bs.length) count k)
  | .callInd fn bs args k =>
    .callInd (collapseArg d count fn) bs (collapseArgs d count args)
      (collapseTFlat (d + bs.length) count k)
  | .stackalloc sz al ts body k =>
    .stackalloc sz al ts (collapseTFlat (d + 1) count body)
      (collapseTFlat (d + ts.length) count k)
  | .jnz c t e =>
    .jnz (collapseArg d count c) (collapseTFlat d count t) (collapseTFlat d count e)
  | .jump j args => .jump j (collapseArgs d count args)
  | .ret vs => .ret (collapseArgs d count vs)
  | .exit f args => .exit f (collapseArgs d count args)
  | .hlt => .hlt
  | .group bs k => .group (collapseTBlocks d count bs) (collapseTFlat d count k)

def collapseTBlocks (d count : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → TBlocks rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (collapseTFlat (d + ts.length) count b) (collapseTBlocks d count bs)
end

def argEq {t : Ty} : Arg K t → Arg K t → Bool
  | .var i, .var j => i == j
  | .imm a, .imm b => toBits t a == toBits t b
  | _, _ => false

end LeanQbe.T.CT
end

public section

namespace LeanQbe.T

open LeanQbe.T.CT

/-! ## Opcode Determinism & Single-Event Leakage Lemmas -/

theorem OpCode.wp_evalDet_of_isDeterministic {sig ts : List Ty}
    (code : OpCode sig ts) (hdet : code.isDeterministic = true)
    (args : Tup Val sig) {P : Tup Val ts → Prop}
    (hw : code.wp args P) :
    code.wp args (fun xs => xs = code.evalDet args ∧ P xs) := by
  cases code with
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fcvt _ _ | vfcvt _ _
  | fptoui _ _ | fptosi _ _ =>
    cases hdet
  | copy _ | declassify _ | neg _ | not _ | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _
    | zext _ _ | sext _ _ | trunc _ _ | ofBool _ | unpair _ _ | bitcast _ _ _
    | shufd _ _ | vmovemask _ | splat _ _ | extractLane _ _ _
    | fneg _ | fabs _ | uitofp _ _ | sitofp _ _ | prefetch _ =>
    rcases args with ⟨_, ⟨⟩⟩
    exact ⟨rfl, hw⟩
  | add _ | sub _ | mul _ | and _ | or _ | xor _ | shl _ | lshr _ | ashr _ | rotl _ | rotr _
    | umulw _ | smulw _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _
    | mkpair _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256msg1 | sha256msg2
    | pcmpMask _ _ | insertLane _ _ _ | perm128 _ _ | permd _ _ =>
    rcases args with ⟨_, _, ⟨⟩⟩
    exact ⟨rfl, hw⟩
  | cmp _ _ _ h | fcmp _ _ _ h =>
    subst h
    rcases args with ⟨_, _, ⟨⟩⟩
    exact ⟨rfl, hw⟩
  | udiv _ | sdiv _ | urem _ | srem _ =>
    rcases args with ⟨_, _, ⟨⟩⟩
    exact ⟨hw.1, rfl, hw.2⟩
  | ternlog _ _ | fshl _ | fshr _ | select _ | addc _ | subb _ | sha256rnds2 =>
    rcases args with ⟨_, _, _, ⟨⟩⟩
    exact ⟨rfl, hw⟩
  | blend _ _ h =>
    subst h
    rcases args with ⟨_, _, _, ⟨⟩⟩
    exact ⟨rfl, hw⟩

theorem OpCode.leakEvents_singleton_of_not_isZeroLeak {prof : DoitProfile} {sig ts : List Ty}
    {code : OpCode sig ts} (hnz : code.isZeroLeak prof = false) (args : Tup Val sig) :
    ∃ ev : LeakEvent, code.leakEvents prof args = [ev] := by
  cases code with
  | declassify _ | prefetch _ | popcnt _ | fsqrt _
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | vfcvt _ _ =>
    rcases args with ⟨_, ⟨⟩⟩
    exact ⟨_, rfl⟩
  | clz _ | cls _ | ctz _ =>
    rcases args with ⟨_, ⟨⟩⟩
    dsimp only [OpCode.isZeroLeak, OpCode.leakEvents] at hnz ⊢
    rw [hnz]
    exact ⟨_, rfl⟩
  | udiv _ | sdiv _ | urem _ | srem _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _
  | fadd _ | fsub _ | fmul _ | fdiv _ | fcmp _ _ _ _ =>
    rcases args with ⟨_, _, ⟨⟩⟩
    exact ⟨_, rfl⟩
  | ffma _ =>
    rcases args with ⟨_, _, _, ⟨⟩⟩
    exact ⟨_, rfl⟩
  | _ =>
    cases hnz

end LeanQbe.T

end
