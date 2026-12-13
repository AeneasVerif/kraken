module

public import LeanQbe.T.CT.Refines
public import LeanQbe.T.TFlatShiftKit
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.TFlatShiftKitLemmas

/-!
# Static Forward Public-Flow Analysis & Soundness (`CT/PublicFlow`)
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

namespace LeanQbe.T.CT

/-! ## Unconditional Validator Soundness of `inferPublicPlan` (`inferPublicPlan_valid`) -/

theorem checkJumpArgsPub_nil (pubEnv : List Bool) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → checkJumpArgsPub pubEnv args [] = true
  | [], () => rfl
  | _ :: _, (_, as) => checkJumpArgsPub_nil pubEnv as

theorem listGet?_pushTypes_allNil :
    (sig : List (List Ty)) → (blkPub : List (List Bool)) →
    (∀ j, (listGet? blkPub j).getD [] = []) →
    ∀ j, (listGet? (pushTypes (sig.map fun _ => ([] : List Bool)) blkPub) j).getD [] = []
  | [], blkPub, hall, j => hall j
  | _ :: sig, blkPub, hall, j => by
    dsimp only [List.map, pushTypes]
    refine listGet?_pushTypes_allNil sig ([] :: blkPub) (fun i => ?_) j
    cases i with
    | zero => rfl
    | succ i => exact hall i

mutual
theorem pushMask_nil : (ts : List Ty) → (env : List Bool) →
    pushMask ts [] env = pushRepeatedBool ts false env
  | [], _ => rfl
  | _ :: ts, env => pushMask_nil ts (false :: env)
theorem checkPubTFlat_leaf_of_allNil {rs : List Ty} (pubEnv : List Bool)
    (blkPub : List (List Bool)) (hblk : ∀ j, (listGet? blkPub j).getD [] = []) :
    (tf : TFlat rs) → checkPubTFlat pubEnv blkPub tf .leaf = true
  | .let_ op k => checkPubTFlat_leaf_of_allNil (stepLetPub pubEnv op) blkPub hblk k
  | .roAddr _ k | .fnAddr _ k => checkPubTFlat_leaf_of_allNil (true :: pubEnv) blkPub hblk k
  | .load _ a k => checkPubTFlat_leaf_of_allNil (false :: markArgPublic pubEnv a) blkPub hblk k
  | .store _ a k => checkPubTFlat_leaf_of_allNil (markArgPublic pubEnv a) blkPub hblk k
  | .call _ bs _ k _ | .callTable _ bs _ _ k =>
    checkPubTFlat_leaf_of_allNil (pushRepeatedBool bs false pubEnv) blkPub hblk k
  | .callInd fn bs _ k =>
    checkPubTFlat_leaf_of_allNil (pushRepeatedBool bs false (markArgPublic pubEnv fn))
      blkPub hblk k
  | .stackalloc _ _ ts body k => by
    dsimp only [checkPubTFlat, PubPlan.branchT, PubPlan.branchE]
    have hnil : ∀ j, (listGet? ([[]] : List (List Bool)) j).getD [] = [] := by
      intro j; cases j <;> rfl
    rw [checkPubTFlat_leaf_of_allNil _ [[]] hnil body,
      checkPubTFlat_leaf_of_allNil _ blkPub hblk k]
    rfl
  | .jnz c t e => by
    dsimp only [checkPubTFlat, PubPlan.branchT, PubPlan.branchE]
    rw [checkPubTFlat_leaf_of_allNil _ blkPub hblk t,
      checkPubTFlat_leaf_of_allNil _ blkPub hblk e]
    rfl
  | .jump j args => by
    dsimp only [checkPubTFlat]
    rw [hblk j]
    exact checkJumpArgsPub_nil pubEnv args
  | .ret _ | .exit _ _ | .hlt => rfl
  | .group (sig := sig) bodies k => by
    dsimp only [checkPubTFlat]
    have hblk' := listGet?_pushTypes_allNil sig blkPub hblk
    rw [checkPubTBlocks_leaf_of_allNil pubEnv _ hblk' bodies,
      checkPubTFlat_leaf_of_allNil pubEnv _ hblk' k]
    rfl

theorem checkPubTBlocks_leaf_of_allNil {rs : List Ty} (pubEnv : List Bool)
    (blkPub : List (List Bool)) (hblk : ∀ j, (listGet? blkPub j).getD [] = []) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    checkPubTBlocks pubEnv blkPub (sig.map fun _ => ([] : List Bool)) bs (leafPlanB sig) = true
  | [], .nil => rfl
  | ts :: _, .cons b bs => by
    unfold checkPubTBlocks
    dsimp only [List.map, leafPlanB]
    rw [checkPubTFlat_leaf_of_allNil (pushMask ts [] pubEnv) blkPub hblk b,
      checkPubTBlocks_leaf_of_allNil pubEnv blkPub hblk bs]
    rfl
end

/-- `inferPublicPlanAux` always produces a plan accepted by `checkPubTFlat` whenever all outer
in-scope blocks in `blkPub` have already been validated (in particular when `blkPub = []` or
fallbacks use `[]`). -/
theorem inferPublicPlanAux_valid_of_allNil {rs : List Ty} (pubEnv : List Bool)
    (blkPub : List (List Bool)) (hblk : ∀ j, (listGet? blkPub j).getD [] = []) :
    (tf : TFlat rs) → checkPubTFlat pubEnv blkPub tf (inferPublicPlanAux pubEnv blkPub tf) = true
  | .let_ op k => inferPublicPlanAux_valid_of_allNil (stepLetPub pubEnv op) blkPub hblk k
  | .roAddr _ k | .fnAddr _ k => inferPublicPlanAux_valid_of_allNil (true :: pubEnv) blkPub hblk k
  | .load _ a k =>
    inferPublicPlanAux_valid_of_allNil (false :: markArgPublic pubEnv a) blkPub hblk k
  | .store _ a k =>
    inferPublicPlanAux_valid_of_allNil (markArgPublic pubEnv a) blkPub hblk k
  | .call _ bs _ k _ | .callTable _ bs _ _ k =>
    inferPublicPlanAux_valid_of_allNil (pushRepeatedBool bs false pubEnv) blkPub hblk k
  | .callInd fn bs _ k =>
    inferPublicPlanAux_valid_of_allNil (pushRepeatedBool bs false (markArgPublic pubEnv fn))
      blkPub hblk k
  | .stackalloc _ _ ts body k => by
    dsimp only [inferPublicPlanAux, checkPubTFlat, PubPlan.branchT, PubPlan.branchE]
    have hnil : ∀ j, (listGet? ([[]] : List (List Bool)) j).getD [] = [] := by
      intro j; cases j <;> rfl
    rw [inferPublicPlanAux_valid_of_allNil _ [[]] hnil body,
      inferPublicPlanAux_valid_of_allNil _ blkPub hblk k]
    rfl
  | .jnz c t e => by
    dsimp only [inferPublicPlanAux, checkPubTFlat, PubPlan.branchT, PubPlan.branchE]
    rw [inferPublicPlanAux_valid_of_allNil _ blkPub hblk t,
      inferPublicPlanAux_valid_of_allNil _ blkPub hblk e]
    rfl
  | .jump j args => by
    dsimp only [inferPublicPlanAux, checkPubTFlat]
    rw [hblk j]
    exact checkJumpArgsPub_nil pubEnv args
  | .ret _ | .exit _ _ | .hlt => rfl
  | .group (sig := sig) bodies k => by
    dsimp only [inferPublicPlanAux]
    split <;> rename_i hlen
    · split <;> rename_i hok
      · dsimp only [checkPubTFlat]
        rw [hlen]
        simp only [↓reduceIte, hok]
      · exact checkPubTFlat_leaf_of_allNil pubEnv blkPub hblk (.group bodies k)
    · exact checkPubTFlat_leaf_of_allNil pubEnv blkPub hblk (.group bodies k)

/-- Every plan produced by `inferPublicPlan as tf` passes the total kernel validator
`checkPubTFlat`. -/
theorem inferPublicPlan_valid (as : List Ty) {rs : List Ty} (tf : TFlat rs) :
    checkPubTFlat (initPubEnv as) [] tf (inferPublicPlan as tf) = true :=
  inferPublicPlanAux_valid_of_allNil (initPubEnv as) [] (fun _ => rfl) tf

/-! ## `EnvMatchesPub` Lookup & Step-Preservation Lemmas -/

theorem castTy_eq_some {V : Ty → Type} {t₁ t₂ : Ty} {v₁ : V t₁} {v₂ : V t₂}
    (h : castTy t₁ t₂ v₁ = some v₂) : ∃ heq : t₁ = t₂, heq ▸ v₁ = v₂ := by
  cases t₁ with
  | bool => cases t₂ with | bool => cases h; exact ⟨rfl, rfl⟩ | _ => nomatch h
  | bits m =>
    cases t₂ with
    | bits n =>
      dsimp only [castTy] at h
      split at h <;> rename_i hmn
      · subst hmn; cases h; exact ⟨rfl, rfl⟩
      · nomatch h
    | _ => nomatch h
  | float f =>
    cases t₂ with
    | float g =>
      dsimp only [castTy] at h
      split at h <;> rename_i hfg
      · subst hfg; cases h; exact ⟨rfl, rfl⟩
      · nomatch h
    | _ => nomatch h
  | pair a₁ b₁ =>
    cases t₂ with
    | pair a₂ b₂ =>
      dsimp only [castTy] at h
      cases h1 : tyDecEq a₁ a₂ <;> rw [h1] at h
      · nomatch h
      · rename_i ha
        cases h2 : tyDecEq b₁ b₂ <;> rw [h2] at h
        · nomatch h
        · rename_i hb; subst ha; subst hb; cases h; exact ⟨rfl, rfl⟩
    | _ => nomatch h

theorem EnvMatchesPub.lookup_eq {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs)
    {idx : Nat} (hpub : listGet? pubEnv idx = some true) :
    ∃ e, listGet? pv idx = some (some e) ∧ listGet? vs idx = some e := by
  induction hm generalizing idx with
  | nil => nomatch hpub
  | consTrue _ ih => cases idx with | zero => exact ⟨_, rfl, rfl⟩ | succ idx => exact ih hpub
  | consFalse _ ih => cases idx with | zero => nomatch hpub | succ idx => exact ih hpub

/-- **Operand-level public evaluation soundness**: whenever `EnvMatchesPub pubEnv pv vs` holds and
`isPublicArg pubEnv a = true`, `evalPubArg pv a` recovers the exact runtime value `a'.val` from
`pv` alone (`0` dependence on secret slots of `vs`). -/
theorem PublicFlow_evalPubArg_sound {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs)
    {t : Ty} {a : Arg K t} {a' : Arg Val t}
    (hpub : isPublicArg pubEnv a = true)
    (hda : denoteArg vs a = some a') :
    evalPubArg pv a = some a'.val := by
  cases a with
  | imm c =>
    cases hda
    rfl
  | var idx =>
    dsimp only [isPublicArg] at hpub
    cases hg : listGet? pubEnv idx with
    | none => rw [hg] at hpub; nomatch hpub
    | some b =>
      rw [hg] at hpub
      cases b with
      | false => nomatch hpub
      | true =>
        obtain ⟨⟨t', v'⟩, hpv, hvs⟩ := hm.lookup_eq hg
        dsimp only [denoteArg, lookupV] at hda
        rw [hvs] at hda
        dsimp only at hda
        dsimp only [evalPubArg, lookupPubV]
        rw [hpv]
        dsimp only
        cases hcast : castTy t' t v' with
        | none => rw [hcast] at hda; nomatch hda
        | some v =>
          rw [hcast] at hda
          cases hda
          rfl

theorem PublicFlow_evalPubArgs_sound {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {args' : Tup (Arg Val) ts} →
    arePublicArgs pubEnv args = true →
    denoteArgs vs args = some args' →
    evalPubArgs pv args = some (vals args')
  | [], (), (), _, _ => rfl
  | _ :: _, (a, as), (a', as'), hpub, hda => by
    simp only [arePublicArgs, Bool.and_eq_true] at hpub
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vs a with
    | none => rw [e₁] at hda; nomatch hda
    | some x =>
      rw [e₁] at hda
      cases e₂ : denoteArgs vs as with
      | none => rw [e₂] at hda; nomatch hda
      | some xs =>
        rw [e₂] at hda
        cases hda
        dsimp only [evalPubArgs, vals]
        rw [PublicFlow_evalPubArg_sound hm hpub.1 e₁,
          PublicFlow_evalPubArgs_sound hm hpub.2 e₂]

theorem EnvMatchesPub.listSet_true {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs) :
    ∀ (idx : Nat) {t : Ty} (v : Val t),
      listGet? vs idx = some ⟨t, v⟩ →
      EnvMatchesPub (listSetBool pubEnv idx true) (listSetPubVal pv idx (some ⟨t, v⟩)) vs := by
  induction hm with
  | nil => intro _ _ _ h; nomatch h
  | consTrue hrest ih =>
    intro idx t v h
    cases idx with
    | zero =>
      cases h
      exact .consTrue hrest
    | succ idx =>
      exact .consTrue (ih idx v h)
  | consFalse hrest ih =>
    intro idx t v h
    cases idx with
    | zero =>
      cases h
      exact .consTrue hrest
    | succ idx =>
      exact .consFalse (ih idx v h)

theorem EnvMatchesPub.markArg {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs)
    {t : Ty} {a : Arg K t} {a' : Arg Val t} (hda : denoteArg vs a = some a') :
    EnvMatchesPub (markArgPublic pubEnv a) (markArgPubVal pv a a'.val) vs := by
  cases a with
  | imm _ => exact hm
  | var idx =>
    dsimp only [denoteArg, lookupV] at hda
    cases hvs : listGet? vs idx with
    | none => rw [hvs] at hda; nomatch hda
    | some e =>
      rw [hvs] at hda
      rcases e with ⟨t', v'⟩
      dsimp only at hda
      cases hc : castTy t' t v' with
      | none => rw [hc] at hda; nomatch hda
      | some v =>
        rw [hc] at hda
        cases hda
        obtain ⟨rfl, rfl⟩ := castTy_eq_some hc
        exact hm.listSet_true idx v' hvs

theorem EnvMatchesPub.pushNone :
    (ts : List Ty) → (xs : Tup Val ts) →
    {pubEnv : List Bool} → {pv : PubValEnv} → {vs : List ((t : Ty) × Val t)} →
    EnvMatchesPub pubEnv pv vs →
    EnvMatchesPub (pushRepeatedBool ts false pubEnv) (pushNonePubVals ts pv) (pushTup xs vs)
  | [], (), _, _, _, hm => hm
  | _ :: ts, (_, xs), _, _, _, hm => EnvMatchesPub.pushNone ts xs (.consFalse hm)

theorem EnvMatchesPub.pushSome :
    {ts : List Ty} → (xs : Tup Val ts) →
    {pubEnv : List Bool} → {pv : PubValEnv} → {vs : List ((t : Ty) × Val t)} →
    EnvMatchesPub pubEnv pv vs →
    EnvMatchesPub (pushRepeatedBool ts true pubEnv) (pushSomePubVals xs pv) (pushTup xs vs)
  | [], (), _, _, _, hm => hm
  | _ :: _, (_, xs), _, _, _, hm => EnvMatchesPub.pushSome xs (.consTrue hm)

theorem EnvMatchesPub.init (as : List Ty) (xs : Tup Val as) :
    EnvMatchesPub (initPubEnv as) (initPubValEnv as) (pushTup xs []) :=
  EnvMatchesPub.pushNone as xs .nil

theorem EnvMatchesPub.pushJump {pubJump : List Bool} {pvJump : PubValEnv}
    {vsJump : List ((t : Ty) × Val t)} (hmJump : EnvMatchesPub pubJump pvJump vsJump) :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {args' : Tup (Arg Val) ts} →
    (mask : List Bool) →
    {pubAmb : List Bool} → {pvAmb : PubValEnv} → {vsAmb : List ((t : Ty) × Val t)} →
    EnvMatchesPub pubAmb pvAmb vsAmb →
    checkJumpArgsPub pubJump args mask = true →
    denoteArgs vsJump args = some args' →
    EnvMatchesPub (pushMask ts mask pubAmb)
      (pushJumpPubVals pvJump args mask pvAmb) (pushTup (vals args') vsAmb)
  | [], (), (), _, _, _, _, hmAmb, _, _ => hmAmb
  | t :: ts, (a, as), (a', as'), b :: bs, _, _, _, hmAmb, hchk, hda => by
    simp only [checkJumpArgsPub, Bool.and_eq_true] at hchk
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vsJump a with
    | none => rw [e₁] at hda; nomatch hda
    | some x =>
      rw [e₁] at hda
      cases e₂ : denoteArgs vsJump as with
      | none => rw [e₂] at hda; nomatch hda
      | some xs =>
        rw [e₂] at hda
        cases hda
        cases b with
        | false =>
          exact EnvMatchesPub.pushJump hmJump bs (.consFalse hmAmb) hchk.2 e₂
        | true =>
          simp only [Bool.not_true, Bool.false_or] at hchk
          have hev := PublicFlow_evalPubArg_sound hmJump hchk.1 e₁
          dsimp only [pushMask, pushJumpPubVals, vals, pushTup]
          rw [hev]
          exact EnvMatchesPub.pushJump hmJump bs (.consTrue hmAmb) hchk.2 e₂
  | _ :: ts, (a, as), (a', as'), [], _, _, _, hmAmb, hchk, hda => by
    dsimp only [checkJumpArgsPub] at hchk
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vsJump a with
    | none => rw [e₁] at hda; nomatch hda
    | some x =>
      rw [e₁] at hda
      cases e₂ : denoteArgs vsJump as with
      | none => rw [e₂] at hda; nomatch hda
      | some xs =>
        rw [e₂] at hda
        cases hda
        dsimp only [pushMask, pushJumpPubVals, vals, pushTup]
        exact EnvMatchesPub.pushJump hmJump [] (.consFalse hmAmb) hchk e₂

theorem evalPublicRetArgs_eq_maskRuntimeRets {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs) :
    {rs : List Ty} → {vsRet : Tup (Arg K) rs} → {vsRet' : Tup (Arg Val) rs} →
    denoteArgs vs vsRet = some vsRet' →
    evalPublicRetArgs pubEnv pv vsRet = maskRuntimeRets pubEnv vsRet (vals vsRet')
  | [], (), (), _ => rfl
  | t :: _, (a, as), (a', as'), hda => by
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vs a with
    | none => rw [e₁] at hda; nomatch hda
    | some x =>
      rw [e₁] at hda
      cases e₂ : denoteArgs vs as with
      | none => rw [e₂] at hda; nomatch hda
      | some xs =>
        rw [e₂] at hda
        cases hda
        dsimp only [evalPublicRetArgs, maskRuntimeRets, vals]
        by_cases hp : isPublicArg pubEnv a = true
        · simp only [hp, ↓reduceIte, PublicFlow_evalPubArg_sound hm hp e₁, Option.map]
          exact congrArg _ (evalPublicRetArgs_eq_maskRuntimeRets hm e₂)
        · have hpf : isPublicArg pubEnv a = false := Bool.eq_false_iff.mpr hp
          simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          exact congrArg _ (evalPublicRetArgs_eq_maskRuntimeRets hm e₂)

theorem asDeclassifyOp?_eq_some {ts : List Ty} {op : Op K ts}
    {t : Ty} {a : Arg K t} {pl : PLift (ts = [t])}
    (h : asDeclassifyOp? op = some ⟨t, a, pl⟩) :
    ∃ hts : ts = [t], hts ▸ op = (⟨.declassify t, (a, ())⟩ : Op K [t]) := by
  rcases op with ⟨code, args⟩
  dsimp only [asDeclassifyOp?] at h
  cases code with
  | declassify td =>
    rcases args with ⟨a₀, ⟨⟩⟩
    dsimp only [matchDeclassifyCode] at h
    cases h
    exact ⟨rfl, rfl⟩
  | _ => simp [matchDeclassifyCode] at h

theorem asPrefetchOp?_eq_some {ts : List Ty} {op : Op K ts}
    {a : Arg K i64} {pl : PLift (ts = [])}
    (h : asPrefetchOp? op = some (a, pl)) :
    ∃ (hts : ts = []) (hint : PrefetchHint),
      hts ▸ op = (⟨.prefetch hint, (a, ())⟩ : Op K []) := by
  rcases op with ⟨code, args⟩
  dsimp only [asPrefetchOp?] at h
  cases code with
  | prefetch hint =>
    rcases args with ⟨a', ⟨⟩⟩
    dsimp only [matchPrefetchCode] at h
    injection h with hpair
    injection hpair with ha _
    subst ha
    exact ⟨rfl, hint, rfl⟩
  | _ => simp [matchPrefetchCode] at h

/-- Forward step soundness for `.let_`: executing `op` in `(ObsSem.ctDefault prof)` produces events
that `stepLetRecon` deterministically consumes while preserving `EnvMatchesPub`. -/
theorem stepLetRecon_sound (prof : DoitProfile) {pubEnv : List Bool} {pv : PubValEnv}
    {vs : List ((t : Ty) × Val t)} (hm : EnvMatchesPub pubEnv pv vs)
    {ts : List Ty} (op : Op K ts) {args' : Tup (Arg Val) op.sig}
    (hda : denoteArgs vs op.args = some args')
    (xs : Tup Val ts)
    (hdet_eq : op.code.isDeterministic = true → xs = op.code.evalDet (vals args')) :
    ∃ (pv' : PubValEnv) (bound : List ((t : Ty) × Val t)),
      EnvMatchesPub (stepLetPub pubEnv op) pv' (pushTup xs vs) ∧
      ∀ (rest : LeakTrace),
        stepLetRecon prof pubEnv pv op (op.code.leakEvents prof (vals args') ++ rest) =
          some (pv', bound, op.code.leakEvents prof (vals args'), rest) := by
  cases hdec : asDeclassifyOp? op with
  | some p =>
    rcases p with ⟨t, a, pl⟩
    have hm_pub : stepLetPub pubEnv op = true :: markArgPublic pubEnv a := by
      dsimp only [stepLetPub]; rw [hdec]
    obtain ⟨rfl, hop⟩ := asDeclassifyOp?_eq_some hdec
    dsimp only at hop
    subst hop
    dsimp only [denoteArgs] at hda
    cases e₁ : denoteArg vs a with
    | none => rw [e₁] at hda; nomatch hda
    | some va =>
      rw [e₁] at hda
      dsimp only at hda
      cases hda
      have hxs : xs = (va.val, ()) := hdet_eq rfl
      subst hxs
      refine ⟨some ⟨t, va.val⟩ :: markArgPubVal pv a va.val, [⟨t, va.val⟩], ?_, fun rest => ?_⟩
      · rw [hm_pub]; exact .consTrue (hm.markArg e₁)
      · dsimp only [stepLetRecon, asDeclassifyOp?, matchDeclassifyCode, vals, OpCode.leakEvents,
          List.singleton_append]
        rw [LeakEvent.decodePublicVal?_publicVal]
  | none =>
    cases hpre : asPrefetchOp? op with
    | some p =>
      rcases p with ⟨a, pl⟩
      have hm_pub : stepLetPub pubEnv op = markArgPublic pubEnv a := by
        dsimp only [stepLetPub]; rw [hdec, hpre]
      obtain ⟨rfl, hint, hop⟩ := asPrefetchOp?_eq_some hpre
      dsimp only at hop
      subst hop
      dsimp only [denoteArgs] at hda
      cases e₁ : denoteArg vs a with
      | none => rw [e₁] at hda; nomatch hda
      | some va =>
        rw [e₁] at hda
        dsimp only at hda
        cases hda
        cases xs
        refine ⟨markArgPubVal pv a va.val, [], ?_, fun _ => rfl⟩
        rw [hm_pub]; exact hm.markArg e₁
    | none =>
      have hsplit : ∀ (rest : LeakTrace),
          (if op.code.isZeroLeak prof then
            some ([], op.code.leakEvents prof (vals args') ++ rest)
          else
            match op.code.leakEvents prof (vals args') ++ rest with
            | ev :: tl => some ([ev], tl)
            | [] => none) =
          some (op.code.leakEvents prof (vals args'), rest) := fun rest => by
        cases hz : op.code.isZeroLeak prof with
        | true =>
          rw [OpCode.leakEvents_eq_nil_of_isZeroLeak hz (vals args')]
          rfl
        | false =>
          obtain ⟨ev, hev⟩ := OpCode.leakEvents_singleton_of_not_isZeroLeak hz (vals args')
          rw [hev]
          rfl
      by_cases hcond : (op.code.isDeterministic && arePublicArgs pubEnv op.args) = true
      · have hc' := hcond
        simp only [Bool.and_eq_true] at hcond
        have hm_pub : stepLetPub pubEnv op = pushRepeatedBool ts true pubEnv := by
          dsimp only [stepLetPub]; rw [hdec, hpre]; simp only [hc', ↓reduceIte]
        refine ⟨pushSomePubVals xs pv, tupToSigmaList xs, hm_pub ▸ hm.pushSome xs, fun rest => ?_⟩
        dsimp only [stepLetRecon]
        rw [hdec, hpre]
        dsimp only
        rw [hsplit rest]
        dsimp only
        simp only [hc', ↓reduceIte, PublicFlow_evalPubArgs_sound hm hcond.2 hda,
          ← hdet_eq hcond.1]
      · have hcf : (op.code.isDeterministic && arePublicArgs pubEnv op.args) = false :=
          Bool.eq_false_iff.mpr hcond
        have hm_pub : stepLetPub pubEnv op = pushRepeatedBool ts false pubEnv := by
          dsimp only [stepLetPub]; rw [hdec, hpre]; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨pushNonePubVals ts pv, [], hm_pub ▸ hm.pushNone ts xs, fun rest => ?_⟩
        dsimp only [stepLetRecon]
        rw [hdec, hpre]
        dsimp only
        rw [hsplit rest]
        dsimp only
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]

/-! ## Uniqueness of `TraceRecon` (`TraceRecon.unique`) -/

/-- `TraceRecon` is deterministic (single-valued): for any AST `(tf, plan)`, initial `PubValEnv`
`pv`, enclosing `benv`, and emitted `LeakTrace` `Δ_src`, at most one `ReconOut` can be derived. -/
theorem TraceRecon.unique {prof : DoitProfile} {rs : List Ty}
    {pubEnv : List Bool} {blkPub : List (List Bool)}
    {tf : TFlat rs} {plan : PubPlan} {pv : PubValEnv} {benv : BlockSyntaxEnv rs}
    {Δ_src : LeakTrace} {out₁ out₂ : ReconOut}
    (h₁ : TraceRecon prof pubEnv blkPub tf plan pv benv Δ_src out₁)
    (h₂ : TraceRecon prof pubEnv blkPub tf plan pv benv Δ_src out₂) :
    out₁ = out₂ := by
  induction h₁ generalizing out₂ with
  | let_ hstep₁ _ ih =>
    cases h₂ with
    | let_ hstep₂ hsub₂ =>
      cases hstep₁.symm.trans hstep₂
      cases ih hsub₂
      rfl
  | load _ ih => cases h₂ with | load hsub₂ => exact ih hsub₂
  | store _ ih => cases h₂ with | store hsub₂ => exact ih hsub₂
  | callRet hsp₁ _ ih =>
    cases h₂ with
    | callRet hsp₂ hsub₂ => cases hsp₁.symm.trans hsp₂; exact ih hsub₂
    | callExit hsp₂ => rw [hsp₁] at hsp₂; nomatch hsp₂
  | callExit hsp₁ =>
    cases h₂ with
    | callRet hsp₂ _ => rw [hsp₁] at hsp₂; nomatch hsp₂
    | callExit _ => rfl
  | callTableRet hsp₁ _ ih =>
    cases h₂ with
    | callTableRet hsp₂ hsub₂ => cases hsp₁.symm.trans hsp₂; exact ih hsub₂
    | callTableExit hsp₂ => rw [hsp₁] at hsp₂; nomatch hsp₂
  | callTableExit hsp₁ =>
    cases h₂ with
    | callTableRet hsp₂ _ => rw [hsp₁] at hsp₂; nomatch hsp₂
    | callTableExit _ => rfl
  | stackalloc _ ih => cases h₂ with | stackalloc hsub₂ => exact ih hsub₂
  | jnzTrue _ ih => cases h₂ with | jnzTrue hsub₂ => exact ih hsub₂
  | jnzFalse _ ih => cases h₂ with | jnzFalse hsub₂ => exact ih hsub₂
  | jump hres₁ _ ih =>
    cases h₂ with
    | jump hres₂ hsub₂ => cases hres₁.symm.trans hres₂; cases ih hsub₂; rfl
  | ret => cases h₂ with | ret => rfl
  | exit => cases h₂ with | exit => rfl
  | group _ ih => cases h₂ with | group hsub₂ => exact ih hsub₂

theorem reconstructPublic_spec {prof : DoitProfile} {as rs : List Ty}
    (f : Func as rs) {Δ_src : LeakTrace} {out : ReconOut}
    (hr : TraceRecon prof (initPubEnv as) [] (reifyFunc f)
      (inferPublicPlan as (reifyFunc f)) (initPubValEnv as) .nil Δ_src out) :
    reconstructPublic prof f Δ_src = out := by
  dsimp only [reconstructPublic]
  have hex : ∃ o, TraceRecon prof (initPubEnv as) [] (reifyFunc f)
      (inferPublicPlan as (reifyFunc f)) (initPubValEnv as) .nil Δ_src o := ⟨out, hr⟩
  simp only [hex, ↓reduceDIte]
  exact TraceRecon.unique (Classical.choose_spec hex) hr

/-! ## `.group` / `resolveJumpLabel` Indexing Lemmas -/

theorem tupToListL_length {L : List Ty → Type} :
    {sig : List (List Ty)} → (Js : Tup L sig) → (tupToListL Js).length = sig.length
  | [], () => rfl
  | _ :: _, (_, Js) => congrArg (· + 1) (tupToListL_length Js)

theorem pushTup_eq_reverse_append_L {L : List Ty → Type} :
    {sig : List (List Ty)} → (Js : Tup L sig) → (acc : List ((ts : List Ty) × L ts)) →
    pushTup Js acc = (tupToListL Js).reverse ++ acc
  | [], (), acc => rfl
  | ts :: _, (J, Js), acc => by
    dsimp only [pushTup, tupToListL]
    rw [pushTup_eq_reverse_append_L Js (⟨ts, J⟩ :: acc), List.reverse_cons, List.append_assoc]
    rfl

theorem pushTypes_eq_reverse_append {α : Type} :
    (xs acc : List α) → pushTypes xs acc = xs.reverse ++ acc
  | [], acc => rfl
  | x :: xs, acc => by
    dsimp only [pushTypes]
    rw [pushTypes_eq_reverse_append xs (x :: acc), List.reverse_cons, List.append_assoc]
    rfl

theorem listGet?_eq_getElem? {α : Type} :
    (xs : List α) → (i : Nat) → listGet? xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGet?_eq_getElem? xs i

theorem listGet?_reverse_append_lt {α : Type} (xs acc : List α) {j : Nat} (hj : j < xs.length) :
    listGet? (xs.reverse ++ acc) j = listGet? xs (xs.length - 1 - j) := by
  rw [listGet?_eq_getElem?, listGet?_eq_getElem?,
    List.getElem?_append_left (by rw [List.length_reverse]; exact hj),
    List.getElem?_reverse hj]

theorem listGet?_reverse_append_ge {α : Type} (xs acc : List α) {j : Nat} (hj : ¬ j < xs.length) :
    listGet? (xs.reverse ++ acc) j = listGet? acc (j - xs.length) := by
  have hle : xs.length ≤ j := Nat.le_of_not_lt hj
  rw [listGet?_eq_getElem?, listGet?_eq_getElem?,
    List.getElem?_append_right (by rw [List.length_reverse]; exact hle), List.length_reverse]

theorem unpackGroupPlan_valid {rs : List Ty} {pubEnv : List Bool} {blkPub : List (List Bool)}
    {sig : List (List Ty)} {bodies : TBlocks rs sig} {k : TFlat rs} {plan : PubPlan}
    (hchk : checkPubTFlat pubEnv blkPub (.group bodies k) plan = true) :
    let (masks, bsPlan, kPlan) := unpackGroupPlan sig plan
    masks.length = sig.length ∧
      checkPubTBlocks pubEnv (pushTypes masks blkPub) masks bodies bsPlan = true ∧
      checkPubTFlat pubEnv (pushTypes masks blkPub) k kPlan = true := by
  cases plan with
  | seq _ | branch _ _ => nomatch hchk
  | group masks bsPlan kPlan =>
    dsimp only [checkPubTFlat, unpackGroupPlan] at hchk ⊢
    by_cases hlen : (masks.length == sig.length) = true
    · simp only [hlen, ↓reduceIte, Bool.and_eq_true] at hchk
      exact ⟨eq_of_beq hlen, hchk.1, hchk.2⟩
    · have hlf : (masks.length == sig.length) = false := Bool.eq_false_iff.mpr hlen
      simp only [hlf, Bool.false_eq_true, ↓reduceIte] at hchk
  | leaf =>
    dsimp only [checkPubTFlat, unpackGroupPlan] at hchk ⊢
    simp only [Bool.and_eq_true] at hchk
    exact ⟨List.length_map _, hchk.1, hchk.2⟩

/-! ## Mask Ordering Helpers for `publicReturnMask` -/

private def maskLe : List Bool → List Bool → Prop
  | true :: bs₁, b₂ :: bs₂ => b₂ = true ∧ maskLe bs₁ bs₂
  | false :: bs₁, _ :: bs₂ => maskLe bs₁ bs₂
  | [], _ => True
  | true :: _, [] => False
  | false :: bs₁, [] => maskLe bs₁ []

private theorem maskLe_refl : (m : List Bool) → maskLe m m
  | [] => trivial
  | true :: bs => ⟨rfl, maskLe_refl bs⟩
  | false :: bs => maskLe_refl bs

private theorem maskLe_nil_imp : (m₁ : List Bool) → maskLe m₁ [] → ∀ m₃, maskLe m₁ m₃
  | [], _, _ => trivial
  | true :: _, h, _ => False.elim h
  | false :: bs₁, h, [] => maskLe_nil_imp bs₁ h []
  | false :: bs₁, h, _ :: bs₃ => maskLe_nil_imp bs₁ h bs₃

private theorem maskLe_trans : (m₁ m₂ m₃ : List Bool) → maskLe m₁ m₂ → maskLe m₂ m₃ → maskLe m₁ m₃
  | [], _, _, _, _ => trivial
  | bs₁, [], m₃, h₁, _ => maskLe_nil_imp bs₁ h₁ m₃
  | true :: _, false :: _, _, ⟨hb, _⟩, _ => nomatch hb
  | true :: _, true :: _, [], ⟨_, _⟩, h₂ => False.elim h₂
  | true :: bs₁, true :: bs₂, _ :: bs₃, ⟨_, h₁⟩, ⟨hb₃, h₂⟩ =>
    ⟨hb₃, maskLe_trans bs₁ bs₂ bs₃ h₁ h₂⟩
  | false :: _, true :: _, [], _, h₂ => False.elim h₂
  | false :: bs₁, false :: bs₂, [], h₁, h₂ => maskLe_trans bs₁ bs₂ [] h₁ h₂
  | false :: bs₁, true :: bs₂, _ :: bs₃, h₁, ⟨_, h₂⟩ => maskLe_trans bs₁ bs₂ bs₃ h₁ h₂
  | false :: bs₁, false :: bs₂, _ :: bs₃, h₁, h₂ => maskLe_trans bs₁ bs₂ bs₃ h₁ h₂

private theorem maskLe_meet_left : (m₁ m₂ : List Bool) → maskLe (meetMask m₁ m₂) m₁
  | true :: bs₁, true :: bs₂ => ⟨rfl, maskLe_meet_left bs₁ bs₂⟩
  | true :: bs₁, false :: bs₂ => maskLe_meet_left bs₁ bs₂
  | false :: bs₁, _ :: bs₂ => maskLe_meet_left bs₁ bs₂
  | [], _ | _ :: _, [] => trivial

private theorem maskLe_meet_right : (m₁ m₂ : List Bool) → maskLe (meetMask m₁ m₂) m₂
  | true :: bs₁, true :: bs₂ => ⟨rfl, maskLe_meet_right bs₁ bs₂⟩
  | true :: bs₁, false :: bs₂ => maskLe_meet_right bs₁ bs₂
  | false :: bs₁, _ :: bs₂ => maskLe_meet_right bs₁ bs₂
  | [], _ | _ :: _, [] => trivial

private theorem projectRetList_maskRuntimeRets :
    {m : List Bool} → {pubEnv : List Bool} → {rs : List Ty} →
    (vsRet : Tup (Arg K) rs) → (r : Tup Val rs) →
    maskLe m (argsPubList pubEnv vsRet) →
    projectRetList m (maskRuntimeRets pubEnv vsRet r) = maskReturnTuple m r
  | b :: bs, pubEnv, _ :: _, (a, as), (v, vs), hle => by
    cases b with
    | false =>
      dsimp only [projectRetList, maskRuntimeRets, maskReturnTuple]
      exact congrArg (none :: ·) (projectRetList_maskRuntimeRets as vs hle)
    | true =>
      rcases hle with ⟨ha, hle'⟩
      dsimp only [projectRetList, maskRuntimeRets, maskReturnTuple]
      simp only [ha, ↓reduceIte]
      exact congrArg (some _ :: ·) (projectRetList_maskRuntimeRets as vs hle')
  | [], _, _ :: _, (_, as), (_, vs), _ => by
    dsimp only [projectRetList, maskRuntimeRets, maskReturnTuple]
    exact congrArg (none :: ·) (projectRetList_maskRuntimeRets as vs trivial)
  | m, _, [], (), (), _ => by cases m <;> rfl

private def optMaskLe (retMask : List Bool) : Option (List Bool) → Prop
  | some m => maskLe retMask m
  | none => True

private theorem optMaskLe_merge {retMask : List Bool} {o₁ o₂ : Option (List Bool)}
    (h : optMaskLe retMask
      (match o₁, o₂ with
       | some m₁, some m₂ => some (meetMask m₁ m₂)
       | some m₁, none => some m₁
       | none, some m₂ => some m₂
       | none, none => none)) :
    optMaskLe retMask o₁ ∧ optMaskLe retMask o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => exact ⟨trivial, trivial⟩
    | some m₂ => exact ⟨trivial, h⟩
  | some m₁ =>
    cases o₂ with
    | none => exact ⟨h, trivial⟩
    | some m₂ =>
      exact ⟨maskLe_trans _ _ _ h (maskLe_meet_left m₁ m₂),
             maskLe_trans _ _ _ h (maskLe_meet_right m₁ m₂)⟩

/-! ## Main Theorem: `PublicFlow.sound` (`wpCt` Prefix/Trace Reconstruction Soundness) -/

theorem tupToListL_same_sig {L₁ L₂ : List Ty → Type} :
    {sig : List (List Ty)} → (Js₁ : Tup L₁ sig) → (Js₂ : Tup L₂ sig) →
    (pos : Nat) → {ts : List Ty} → {J₁ : L₁ ts} →
    lookupTupListL Js₁ pos ts = some J₁ →
    ∃ J₂ : L₂ ts, lookupTupListL Js₂ pos ts = some J₂
  | [], (), (), _, _, _, h => nomatch h
  | ts₀ :: _, (_, _), (J₂₀, _), 0, ts, _, h => by
    dsimp only [lookupTupListL, tupToListL, listGet?, castListTy] at h ⊢
    cases hdec : listTyDecEq ts₀ ts <;> rw [hdec] at h
    · nomatch h
    · rename_i heq; subst heq; exact ⟨J₂₀, rfl⟩
  | _ :: _, (_, Js₁), (_, Js₂), pos + 1, _, _, h =>
    tupToListL_same_sig Js₁ Js₂ pos h

theorem getBlockAtPos?_some_of_lookupL {rs : List Ty} {L : List Ty → Type}
    {pubAmb : List Bool} {blkPubGrp : List (List Bool)} :
    {sig : List (List Ty)} → (pos : Nat) → (Js : Tup L sig) →
    (bodies : TBlocks rs sig) → (bsPlan : PubPlanB) → (masks : List (List Bool)) →
    masks.length = sig.length →
    checkPubTBlocks pubAmb blkPubGrp masks bodies bsPlan = true →
    ∀ {ts : List Ty} {J : L ts},
      lookupTupListL Js pos ts = some J →
      ∃ (body : TFlat rs) (bPlan : PubPlan) (bMask : List Bool),
        getBlockAtPos? ts pos bodies bsPlan masks = some (body, bPlan, bMask) ∧
        bMask = (listGet? masks pos).getD []
  | [], _, (), .nil, _, _, _, _, _, _, hl => nomatch hl
  | ts₀ :: _, 0, (_, _), .cons b _, bp, ms, hlen, hchkB, ts, _, hl => by
    cases ms with
    | nil => cases hlen
    | cons m₀ _ =>
      cases bp with
      | nil => nomatch hchkB
      | cons bp₀ _ =>
        dsimp only [lookupTupListL, tupToListL, listGet?, castListTy] at hl
        cases hdec : listTyDecEq ts₀ ts <;> rw [hdec] at hl
        · nomatch hl
        · rename_i heq; subst heq
          refine ⟨b, bp₀, m₀, ?_, rfl⟩
          unfold getBlockAtPos?
          cases hself : listTyDecEq ts₀ ts₀ with
          | isFalse hne => exact absurd rfl hne
          | isTrue _ => rfl
  | _ :: _, pos + 1, (_, Js), .cons _ bs, bp, ms, hlen, hchkB, _, _, hl => by
    cases ms with
    | nil => cases hlen
    | cons _ msTail =>
      cases bp with
      | nil => nomatch hchkB
      | cons _ bpTail =>
        unfold checkPubTBlocks at hchkB
        simp only [Bool.and_eq_true] at hchkB
        exact getBlockAtPos?_some_of_lookupL pos Js bs bpTail msTail
          (Nat.succ.inj hlen) hchkB.2 hl

theorem GroupLabelInv.resolve {rs : List Ty}
    {BlockOblig : List Bool → List (List Bool) → TFlat rs → PubPlan → PubValEnv →
      BlockSyntaxEnv rs → LeakTrace → (LeakTrace → Prop) → Prop}
    {benv : BlockSyntaxEnv rs} {blkPub : List (List Bool)}
    {ls₁ ls₂ : List ((ts : List Ty) × ContG LeakTrace ts)}
    (hinv : GroupLabelInv BlockOblig benv blkPub ls₁ ls₂) :
    ∀ (j : Nat) {ts : List Ty} {J₁ : ContG LeakTrace ts},
      lookupL ls₁ ts j = some J₁ →
      ∃ (J₂ : ContG LeakTrace ts) (body : TFlat rs) (bPlan : PubPlan)
        (bMask pubAmb : List Bool) (blkPubGrp : List (List Bool))
        (pvAmb : PubValEnv) (vsAmb : List ((t : Ty) × Val t))
        (benvGrp : BlockSyntaxEnv rs),
        lookupL ls₂ ts j = some J₂ ∧
        resolveJumpLabel ts benv j =
          some (body, bPlan, bMask, pubAmb, blkPubGrp, pvAmb, benvGrp) ∧
        bMask = (listGet? blkPub j).getD [] ∧
        EnvMatchesPub pubAmb pvAmb vsAmb ∧
        (∀ (xs : Tup Val ts) (m' : Mem 64) (tr_src : LeakTrace),
          J₁ xs m' tr_src →
          ∀ (pvIn : PubValEnv),
            EnvMatchesPub (pushMask ts bMask pubAmb) pvIn (pushTup xs vsAmb) →
            BlockOblig (pushMask ts bMask pubAmb) blkPubGrp body bPlan pvIn benvGrp tr_src
              (J₂ xs m')) := by
  induction hinv with
  | nil => intro _ _ _ h; nomatch h
  | @layer sig bodies bsPlan masks pubAmb blkPubAmb pvAmb vsAmb benvRest ls₁Rest ls₂Rest Js₁ Js₂
      hlen hchkB hmAmb hJ _ ih =>
    intro j ts J₁ hl₁
    by_cases hj : j < sig.length
    · have hl₁' : lookupTupListL Js₁ (sig.length - 1 - j) ts = some J₁ := by
        dsimp only [lookupL, lookupTupListL] at hl₁ ⊢
        rw [pushTup_eq_reverse_append_L,
          listGet?_reverse_append_lt _ _ (by rw [tupToListL_length]; exact hj),
          tupToListL_length] at hl₁
        exact hl₁
      obtain ⟨J₂, hl₂'⟩ := tupToListL_same_sig Js₁ Js₂ (sig.length - 1 - j) hl₁'
      obtain ⟨body, bPlan, bMask, hget, hmask⟩ :=
        getBlockAtPos?_some_of_lookupL (sig.length - 1 - j) Js₁ bodies bsPlan masks hlen hchkB hl₁'
      have hl₂ : lookupL (pushTup Js₂ ls₂Rest) ts j = some J₂ := by
        dsimp only [lookupL]
        rw [pushTup_eq_reverse_append_L,
          listGet?_reverse_append_lt _ _ (by rw [tupToListL_length]; exact hj),
          tupToListL_length]
        exact hl₂'
      have hblk_j :
          listGet? (pushTypes masks blkPubAmb) j = listGet? masks (sig.length - 1 - j) := by
        rw [pushTypes_eq_reverse_append,
          listGet?_reverse_append_lt _ _ (by rw [hlen]; exact hj), hlen]
      have hres : resolveJumpLabel ts
          (.cons ⟨sig, bodies, bsPlan, masks, pubAmb, blkPubAmb, pvAmb⟩ benvRest) j =
          some (body, bPlan, bMask, pubAmb, pushTypes masks blkPubAmb, pvAmb,
            .cons ⟨sig, bodies, bsPlan, masks, pubAmb, blkPubAmb, pvAmb⟩ benvRest) := by
        dsimp only [resolveJumpLabel]; simp only [hj, ↓reduceIte]; rw [hget]
      exact ⟨J₂, body, bPlan, bMask, pubAmb, pushTypes masks blkPubAmb, pvAmb, vsAmb, _,
        hl₂, hres, hmask.trans (congrArg (Option.getD · []) hblk_j.symm), hmAmb,
        hJ (sig.length - 1 - j) hl₁' hl₂' hget⟩
    · have hl₁' : lookupL ls₁Rest ts (j - sig.length) = some J₁ := by
        dsimp only [lookupL] at hl₁ ⊢
        rw [pushTup_eq_reverse_append_L,
          listGet?_reverse_append_ge _ _ (by rw [tupToListL_length]; exact hj),
          tupToListL_length] at hl₁
        exact hl₁
      obtain ⟨J₂, body, bPlan, bMask, pAmb, bpGrp, pvA, vsA, benvG,
          hl₂', hres', hmask', hmA, hstep⟩ := ih (j - sig.length) hl₁'
      have hl₂ : lookupL (pushTup Js₂ ls₂Rest) ts j = some J₂ := by
        dsimp only [lookupL] at hl₂' ⊢
        rw [pushTup_eq_reverse_append_L,
          listGet?_reverse_append_ge _ _ (by rw [tupToListL_length]; exact hj),
          tupToListL_length]
        exact hl₂'
      have hblk_j :
          listGet? (pushTypes masks blkPubAmb) j = listGet? blkPubAmb (j - sig.length) := by
        rw [pushTypes_eq_reverse_append,
          listGet?_reverse_append_ge _ _ (by rw [hlen]; exact hj), hlen]
      have hres : resolveJumpLabel ts
          (.cons ⟨sig, bodies, bsPlan, masks, pubAmb, blkPubAmb, pvAmb⟩ benvRest) j =
          some (body, bPlan, bMask, pAmb, bpGrp, pvA, benvG) := by
        dsimp only [resolveJumpLabel]; simp only [hj, ↓reduceIte]; exact hres'
      exact ⟨J₂, body, bPlan, bMask, pAmb, bpGrp, pvA, vsA, benvG,
        hl₂, hres, hmask'.trans (congrArg (Option.getD · []) hblk_j.symm), hmA, hstep⟩
  | @done ts₀ k kPlan pubAmb blkPubAmb pvAmb vsAmb benvAmb done₁ done₂ hmAmb hdone =>
    intro j ts J₁ hl₁
    cases j with
    | succ _ => dsimp only [lookupL, listGet?] at hl₁; nomatch hl₁
    | zero =>
      dsimp only [lookupL, listGet?, castListTy] at hl₁
      cases hdec : listTyDecEq ts₀ ts with
      | isFalse _ => rw [hdec] at hl₁; nomatch hl₁
      | isTrue heq =>
        subst heq; rw [hdec] at hl₁; cases hl₁
        refine ⟨done₂, k, kPlan, [], pubAmb, blkPubAmb, pvAmb, vsAmb, benvAmb,
          ?_, ?_, rfl, hmAmb, hdone⟩
        · dsimp only [lookupL, listGet?, castListTy]; rw [hdec]
        · dsimp only [resolveJumpLabel]; rw [hdec]
theorem buildGroupJs₁_lookup {rs : List Ty}
    (BlockOblig : List Bool → List (List Bool) → TFlat rs → PubPlan → PubValEnv →
      BlockSyntaxEnv rs → LeakTrace → (LeakTrace → Prop) → Prop)
    (pubAmb : List Bool) (blkPubGrp : List (List Bool))
    (vsAmb : List ((t : Ty) × Val t)) (benvGrp : BlockSyntaxEnv rs) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (bp : PubPlanB) →
    (ms : List (List Bool)) → (Js₂ : Tup (ContG LeakTrace) sig) →
    (pos : Nat) → {ts : List Ty} → {J₁ J₂ : ContG LeakTrace ts} →
    {body : TFlat rs} → {bPlan : PubPlan} → {bMask : List Bool} →
    lookupTupListL (buildGroupJs₁ BlockOblig pubAmb blkPubGrp vsAmb benvGrp bodies bp ms Js₂)
      pos ts = some J₁ →
    lookupTupListL Js₂ pos ts = some J₂ →
    getBlockAtPos? ts pos bodies bp ms = some (body, bPlan, bMask) →
    ∀ (xs : Tup Val ts) (m' : Mem 64) (tr_src : LeakTrace),
      J₁ xs m' tr_src →
      ∀ (pvIn : PubValEnv),
        EnvMatchesPub (pushMask ts bMask pubAmb) pvIn (pushTup xs vsAmb) →
        BlockOblig (pushMask ts bMask pubAmb) blkPubGrp body bPlan pvIn benvGrp tr_src
          (J₂ xs m')
  | _, .nil, _, _, () => fun _ _ _ _ _ _ _ _ _ hg => by
    unfold getBlockAtPos? at hg; nomatch hg
  | _, .cons (ts := ts₀) _ bs, bp, ms, (_, Js₂) => by
    intro pos ts J₁ J₂ body bPlan bMask h₁ h₂ hg
    cases pos with
    | zero =>
      dsimp only [lookupTupListL, buildGroupJs₁, tupToListL, listGet?, castListTy,
        getBlockAtPos?] at h₁ h₂ hg
      cases hdec : listTyDecEq ts₀ ts with
      | isFalse _ => rw [hdec] at hg; nomatch hg
      | isTrue heq =>
        subst heq; rw [hdec] at h₁ h₂ hg
        cases h₁; cases h₂; cases hg
        intro xs m' tr_src hj; exact hj
    | succ pos =>
      dsimp only [lookupTupListL, buildGroupJs₁, tupToListL, listGet?, getBlockAtPos?] at h₁ h₂ hg
      exact buildGroupJs₁_lookup BlockOblig pubAmb blkPubGrp vsAmb benvGrp
        bs _ ms.tail Js₂ pos h₁ h₂ hg

private abbrev ReconOblig (prof : DoitProfile) {rs : List Ty} (retMask : List Bool)
    (P_ret : Tup Val rs → LeakTrace → Prop)
    (P_exit : Sym → (cs : List Ty) → Tup Val cs → LeakTrace → Prop)
    (pubIn : List Bool) (blkPubGrp : List (List Bool)) (body : TFlat rs) (bPlan : PubPlan)
    (pvIn : PubValEnv) (benvGrp : BlockSyntaxEnv rs) (tr_src : LeakTrace)
    (kJ₂ : LeakTrace → Prop) : Prop :=
  (∀ r Δ_rem out,
    TraceRecon prof pubIn blkPubGrp body bPlan pvIn benvGrp Δ_rem out →
    projectRetList retMask out.retVals = maskReturnTuple retMask r →
    P_ret r (tr_src ++ Δ_rem)) →
  (∀ g cs ys Δ_rem out,
    TraceRecon prof pubIn blkPubGrp body bPlan pvIn benvGrp Δ_rem out →
    P_exit g cs ys (tr_src ++ Δ_rem)) →
  kJ₂ tr_src

private abbrev ReconLabelInv (prof : DoitProfile) {rs : List Ty} (retMask : List Bool)
    (P_ret : Tup Val rs → LeakTrace → Prop)
    (P_exit : Sym → (cs : List Ty) → Tup Val cs → LeakTrace → Prop) :=
  GroupLabelInv (ReconOblig prof retMask P_ret P_exit)

private theorem ctWf_call_balanced_post {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    (f : Sym) {as_cal bs : List Ty} (vargs : Tup Val as_cal) (m : Mem 64) (tr_src : LeakTrace)
    {P : PostG LeakTrace bs} {E : XPostG LeakTrace}
    (hsp : Γ.call f as_cal bs vargs m (tr_src ++ [.call f]) P E) :
    ∃ (P' : PostG LeakTrace bs) (E' : XPostG LeakTrace),
      Γ.call f as_cal bs vargs m (tr_src ++ [.call f]) P' E' ∧
      (∀ r m' w, P' r m' w → ∃ Δ, w = (tr_src ++ [.call f]) ++ Δ ∧ IsRetTrace Δ ∧ P r m' w) ∧
      (∀ g cs ys m' w, E' g cs ys m' w →
        ∃ Δ, w = (tr_src ++ [.call f]) ++ Δ ∧ IsExitTrace Δ ∧ E g cs ys m' w) := by
  let tr_c := tr_src ++ [.call f]
  have hspB := hΓ.balanced f as_cal bs vargs m _ _
    ((hΓ.shiftInv f as_cal bs vargs m tr_c [] P E).mp (by simpa [tr_c] using hsp))
  let P' : PostG LeakTrace bs := fun r m' w => ∃ Δ, w = tr_c ++ Δ ∧ IsRetTrace Δ ∧ P r m' w
  let E' : XPostG LeakTrace :=
    fun g cs ys m' w => ∃ Δ, w = tr_c ++ Δ ∧ IsExitTrace Δ ∧ E g cs ys m' w
  have hP : (fun r m' Δ => P' r m' (tr_c ++ Δ)) =
      fun r m' Δ => IsRetTrace Δ ∧ P r m' (tr_c ++ Δ) :=
    funext fun _ => funext fun _ => funext fun Δ => propext
      ⟨fun ⟨_, heq, hr, hp⟩ => ⟨List.append_cancel_left heq ▸ hr, hp⟩,
       fun ⟨hr, hp⟩ => ⟨Δ, rfl, hr, hp⟩⟩
  have hE : (fun g cs ys m' Δ => E' g cs ys m' (tr_c ++ Δ)) =
      fun g cs ys m' Δ => IsExitTrace Δ ∧ E g cs ys m' (tr_c ++ Δ) :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun Δ => propext
      ⟨fun ⟨_, heq, hr, he⟩ => ⟨List.append_cancel_left heq ▸ hr, he⟩,
       fun ⟨hr, he⟩ => ⟨Δ, rfl, hr, he⟩⟩
  exact ⟨P', E', by simpa [tr_c] using
    (hΓ.shiftInv f as_cal bs vargs m tr_c [] P' E').mpr (by rwa [hP, hE]),
    fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩
mutual
private theorem wpCt_traceRecon_of_denote (prof : DoitProfile)
    {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf) {rs : List Ty}
    (retMask : List Bool)
    (P_ret : Tup Val rs → LeakTrace → Prop)
    (P_exit : Sym → (cs : List Ty) → Tup Val cs → LeakTrace → Prop) :
    (tf : TFlat rs) → (plan : PubPlan) →
    (pubEnv : List Bool) → (blkPub : List (List Bool)) →
    checkPubTFlat pubEnv blkPub tf plan = true →
    optMaskLe retMask (publicReturnMaskAux pubEnv blkPub tf plan) →
    (vs : List ((t : Ty) × Val t)) → (pv : PubValEnv) →
    EnvMatchesPub pubEnv pv vs →
    (benv : BlockSyntaxEnv rs) →
    (ls₁ ls₂ : List ((ts : List Ty) × ContG LeakTrace ts)) →
    ReconLabelInv prof retMask P_ret P_exit benv blkPub ls₁ ls₂ →
    ∀ (Q₀ : PostG LeakTrace rs) (X₀ : XPostG LeakTrace) (m : Mem 64) (tr_src : LeakTrace),
      (∀ r Δ_rem out,
        TraceRecon prof pubEnv blkPub tf plan pv benv Δ_rem out →
        projectRetList retMask out.retVals = maskReturnTuple retMask r →
        P_ret r (tr_src ++ Δ_rem)) →
      (∀ g cs ys Δ_rem out,
        TraceRecon prof pubEnv blkPub tf plan pv benv Δ_rem out →
        P_exit g cs ys (tr_src ++ Δ_rem)) →
      wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
        (denote Val (ContG LeakTrace) tf vs ls₁) m tr_src →
      wpGen (ObsSem.ctDefault prof) Γ
        (fun r m' w => P_ret r w ∧ Q₀ r m' w)
        (fun g cs ys m' w => P_exit g cs ys w ∧ X₀ g cs ys m' w)
        (denote Val (ContG LeakTrace) tf vs ls₂) m tr_src
  | .let_ op k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv, ls₁, ls₂, hls,
      Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArgs vs op.args with
    | none => rw [hda] at hw; exact False.elim hw
    | some args' =>
      rw [hda] at hw
      dsimp only [wpGen, Op.wp, ObsSem.ctDefault] at hw ⊢
      by_cases hdet : op.code.isDeterministic = true
      · refine OpCode.wp_mono op.code _ (fun xs ⟨heq, hrest⟩ => ?_)
          (OpCode.wp_evalDet_of_isDeterministic op.code hdet (vals args') hw)
        obtain ⟨pv', bound, hm', hstep⟩ := stepLetRecon_sound prof hm op hda xs (fun _ => heq)
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.seqK (stepLetPub pubEnv op) blkPub hchk hopt (pushTup xs vs) pv' hm' benv
          ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ op.code.leakEvents prof (vals args')) ?_ ?_ hrest
        · intro r Δ_rem out htr hret
          rw [List.append_assoc]
          exact hQ r _ ⟨bound ++ out.ssaLog, out.retVals⟩ (.let_ (hstep Δ_rem) htr) hret
        · intro g cs ys Δ_rem out htr
          rw [List.append_assoc]
          exact hX g cs ys _ ⟨bound ++ out.ssaLog, out.retVals⟩ (.let_ (hstep Δ_rem) htr)
      · refine OpCode.wp_mono op.code _ (fun xs hrest => ?_) hw
        obtain ⟨pv', bound, hm', hstep⟩ :=
          stepLetRecon_sound prof hm op hda xs (fun hd => absurd hd hdet)
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.seqK (stepLetPub pubEnv op) blkPub hchk hopt (pushTup xs vs) pv' hm' benv
          ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ op.code.leakEvents prof (vals args')) ?_ ?_ hrest
        · intro r Δ_rem out htr hret
          rw [List.append_assoc]
          exact hQ r _ ⟨bound ++ out.ssaLog, out.retVals⟩ (.let_ (hstep Δ_rem) htr) hret
        · intro g cs ys Δ_rem out htr
          rw [List.append_assoc]
          exact hX g cs ys _ ⟨bound ++ out.ssaLog, out.retVals⟩ (.let_ (hstep Δ_rem) htr)
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw => hw
  | .callInd fn _ args _, _, _, _, _, _, vs, _, _, _, _, _, _, _, _, _, _, _, _, hw => by
    dsimp only [denote] at hw
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at hw <;> exact False.elim hw
  | .load t a k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv, ls₁, ls₂, hls,
      Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArg vs a with
    | none => rw [hda] at hw; exact False.elim hw
    | some a' =>
      rw [hda] at hw; rcases hw with ⟨v, hv, hk⟩; refine ⟨v, hv, ?_⟩
      change wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀ _ m (tr_src ++ [.load t a'.val]) at hk
      change wpGen (ObsSem.ctDefault prof) Γ _ _ _ m (tr_src ++ [.load t a'.val])
      refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
        k plan.seqK (false :: markArgPublic pubEnv a) blkPub hchk hopt
        (⟨t, v⟩ :: vs) (none :: markArgPubVal pv a a'.val) (.consFalse (hm.markArg hda))
        benv ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ [.load t a'.val]) ?_ ?_ hk
      · intro r Δ_rem out htr hret
        rw [List.append_assoc, List.singleton_append]; exact hQ r _ out (.load htr) hret
      · intro g cs ys Δ_rem out htr
        rw [List.append_assoc, List.singleton_append]; exact hX g cs ys _ out (.load htr)
  | .store v a k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv, ls₁, ls₂, hls,
      Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at hw; exact False.elim hw
    | some v' =>
      rw [hdv] at hw
      cases hda : denoteArg vs a with
      | none => rw [hda] at hw; exact False.elim hw
      | some a' =>
        rw [hda] at hw; rcases hw with ⟨hok, hk⟩; refine ⟨hok, ?_⟩
        change wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀ _ _ (tr_src ++ [.store _ a'.val]) at hk
        change wpGen (ObsSem.ctDefault prof) Γ _ _ _ _ (tr_src ++ [.store _ a'.val])
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.seqK (markArgPublic pubEnv a) blkPub hchk hopt
          vs (markArgPubVal pv a a'.val) (hm.markArg hda)
          benv ls₁ ls₂ hls Q₀ X₀ _ (tr_src ++ [.store _ a'.val]) ?_ ?_ hk
        · intro r Δ_rem out htr hret
          rw [List.append_assoc, List.singleton_append]; exact hQ r _ out (.store htr) hret
        · intro g cs ys Δ_rem out htr
          rw [List.append_assoc, List.singleton_append]; exact hX g cs ys _ out (.store htr)
  | .call f (as := as_cal) bs args k _, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv,
      ls₁, ls₂, hls, Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at hw; exact False.elim hw
    | some args' =>
      rw [hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
      rcases hw with ⟨P, E, hsp, hk, hex⟩
      obtain ⟨P', E', hsp', hP', hE'⟩ := ctWf_call_balanced_post hΓ f (vals args') m tr_src hsp
      refine ⟨P', E', hsp', fun r_cal m₁ w hp' => ?_, fun g cs ys m₁ w he' => ?_⟩
      · obtain ⟨Δ_cal, rfl, hretCal, hp⟩ := hP' r_cal m₁ w hp'
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.seqK (pushRepeatedBool bs false pubEnv) blkPub hchk hopt
          (pushTup r_cal vs) (pushNonePubVals bs pv) (hm.pushNone bs r_cal)
          benv ls₁ ls₂ hls Q₀ X₀ m₁ ((tr_src ++ [.call f]) ++ Δ_cal) ?_ ?_ (hk r_cal m₁ _ hp)
        · intro r Δ_rem out htr hret
          simp only [List.append_assoc, List.singleton_append]
          exact hQ r _ out (.callRet (splitAtMatchingRet_retTrace hretCal Δ_rem) htr) hret
        · intro g cs ys Δ_rem out htr
          simp only [List.append_assoc, List.singleton_append]
          exact hX g cs ys _ out (.callRet (splitAtMatchingRet_retTrace hretCal Δ_rem) htr)
      · obtain ⟨Δ_cal, rfl, hexCal, he⟩ := hE' g cs ys m₁ w he'
        refine ⟨?_, hex g cs ys m₁ _ he⟩
        simp only [List.append_assoc, List.singleton_append]
        exact hX g cs ys _ ⟨[], []⟩ (.callExit (splitAtMatchingRet_exitTrace hexCal))
  | .callTable tbl (as := as_cal) bs idx args k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm,
      benv, ls₁, ls₂, hls, Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    rcases hdi : denoteArg vs idx with _ | idx'
    · rw [hdi] at hw; exact False.elim hw
    · rcases hda : denoteArgs vs args with _ | args'
      · rw [hdi, hda] at hw; exact False.elim hw
      · rw [hdi, hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
        rcases hw with ⟨f, hf, P, E, hsp, hk, hex⟩
        let tr_p := tr_src ++ [.callTable tbl.name idx'.val]
        obtain ⟨P', E', hsp', hP', hE'⟩ := ctWf_call_balanced_post hΓ f (vals args') m tr_p
          (by simpa [tr_p, List.append_assoc] using hsp)
        refine ⟨f, hf, P', E', by simpa [tr_p, List.append_assoc] using hsp',
          fun r_cal m₁ w hp' => ?_, fun g cs ys m₁ w he' => ?_⟩
        · obtain ⟨Δ_cal, rfl, hretCal, hp⟩ := hP' r_cal m₁ w hp'
          refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit k plan.seqK
            (pushRepeatedBool bs false pubEnv) blkPub hchk hopt (pushTup r_cal vs)
            (pushNonePubVals bs pv) (hm.pushNone bs r_cal) benv ls₁ ls₂ hls Q₀ X₀ m₁
            ((tr_p ++ [.call f]) ++ Δ_cal) ?_ ?_ (hk r_cal m₁ _ hp)
          · intro r Δ_rem out htr hret
            simp only [tr_p, List.append_assoc, List.cons_append, List.nil_append]
            exact hQ r _ out (.callTableRet (splitAtMatchingRet_retTrace hretCal Δ_rem) htr) hret
          · intro g cs ys Δ_rem out htr
            simp only [tr_p, List.append_assoc, List.cons_append, List.nil_append]
            exact hX g cs ys _ out (.callTableRet (splitAtMatchingRet_retTrace hretCal Δ_rem) htr)
        · obtain ⟨Δ_cal, rfl, hexCal, he⟩ := hE' g cs ys m₁ w he'
          refine ⟨?_, hex g cs ys m₁ _ he⟩
          simp only [tr_p, List.append_assoc, List.cons_append, List.nil_append]
          exact hX g cs ys _ ⟨[], []⟩ (.callTableExit (splitAtMatchingRet_exitTrace hexCal))
  | .stackalloc size align ts body k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv,
      ls₁, ls₂, hls, Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote, wpGen, ObsSem.ctDefault] at hw ⊢
    dsimp only [checkPubTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
    dsimp only [publicReturnMaskAux] at hopt
    obtain ⟨hoptB, hoptK⟩ := optMaskLe_merge hopt
    refine ⟨hw.1, fun p bs hal hlen m_all hm_all done₂ hdone₂ => ?_⟩
    let benvB : BlockSyntaxEnv rs := .done ts k plan.branchE pubEnv blkPub pv benv
    let done₁ : ContG LeakTrace ts := fun res m_out tr_b =>
      ∀ (pvIn : PubValEnv),
        EnvMatchesPub (pushMask ts [] pubEnv) pvIn (pushTup res vs) →
        ReconOblig prof retMask P_ret P_exit (pushMask ts [] pubEnv) blkPub k plan.branchE
          pvIn benv tr_b (done₂ res m_out)
    have hlsB : ReconLabelInv prof retMask P_ret P_exit benvB [[]] [⟨ts, done₁⟩] [⟨ts, done₂⟩] :=
      .done hm fun _ _ _ hd pvIn hmIn => hd pvIn hmIn
    have hdone₁ : ∀ res m_out tr_b,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
          wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
            (denote Val (ContG LeakTrace) k (pushTup res vs) ls₁) m' tr_b) →
        done₁ res m_out tr_b := by
      intro res m_out tr_b ⟨m', hm', hwk⟩ pvIn hmIn hQk hXk
      rw [pushMask_nil] at hQk hXk hmIn
      exact hdone₂ res m_out tr_b ⟨m', hm',
        wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          k plan.branchE (pushRepeatedBool ts false pubEnv) blkPub hchk.2 hoptK
          (pushTup res vs) pvIn hmIn benv ls₁ ls₂ hls Q₀ X₀ m' tr_b hQk hXk hwk⟩
    have hb := wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
      body plan.branchT (false :: pubEnv) [[]] hchk.1 hoptB
      (⟨i64, p⟩ :: vs) (none :: pv) (.consFalse hm) benvB [⟨ts, done₁⟩] [⟨ts, done₂⟩] hlsB
      (fun r m_out w => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q₀ r m' w)
      (fun g cs ys m_out w =>
        (Std.ExtHashMap.sep (fun m' => X₀ g cs ys m' w) (region p size)) m_out)
      m_all tr_src
      (fun r Δ_rem out htr hret => hQ r Δ_rem out (.stackalloc htr) hret)
      (fun g cs ys Δ_rem out htr => hX g cs ys Δ_rem out (.stackalloc htr))
      (hw.2 p bs hal hlen m_all hm_all done₁ hdone₁)
    exact wpGen_mono (ObsSem.ctDefault_mono prof) Γ
      (fun _ _ _ ⟨hp, m', hm', hq⟩ => ⟨m', hm', hp, hq⟩)
      (fun _ _ _ _ _ ⟨hp, hsep⟩ =>
        Std.ExtHashMap.sep_mono (fun _ hx => ⟨hp, hx⟩) (fun _ hr => hr) hsep)
      _ m_all tr_src hb
  | .jnz c t e, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv, ls₁, ls₂, hls,
      Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hdc : denoteArg vs c with
    | none => rw [hdc] at hw; exact False.elim hw
    | some c' =>
      rw [hdc] at hw; dsimp only [checkPubTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
      dsimp only [publicReturnMaskAux] at hopt
      obtain ⟨hoptT, hoptE⟩ := optMaskLe_merge hopt
      refine ⟨fun hc1 => ?_, fun hc0 => ?_⟩
      · have hmc : EnvMatchesPub (markArgPublic pubEnv c) (markArgPubVal pv c true) vs := by
          simpa [hc1] using hm.markArg hdc
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          t plan.branchT (markArgPublic pubEnv c) blkPub hchk.1 hoptT vs _ hmc
          benv ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ [.branch c'.val]) ?_ ?_ (hw.1 hc1)
        · intro r Δ_rem out htr hret
          rw [hc1, List.append_assoc, List.singleton_append]; exact hQ r _ out (.jnzTrue htr) hret
        · intro g cs ys Δ_rem out htr
          rw [hc1, List.append_assoc, List.singleton_append]; exact hX g cs ys _ out (.jnzTrue htr)
      · have hmc : EnvMatchesPub (markArgPublic pubEnv c) (markArgPubVal pv c false) vs := by
          simpa [hc0] using hm.markArg hdc
        refine wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
          e plan.branchE (markArgPublic pubEnv c) blkPub hchk.2 hoptE vs _ hmc
          benv ls₁ ls₂ hls Q₀ X₀ m (tr_src ++ [.branch c'.val]) ?_ ?_ (hw.2 hc0)
        · intro r Δ_rem out htr hret
          rw [hc0, List.append_assoc, List.singleton_append]; exact hQ r _ out (.jnzFalse htr) hret
        · intro g cs ys Δ_rem out htr
          rw [hc0, List.append_assoc, List.singleton_append]; exact hX g cs ys _ out (.jnzFalse htr)
  | .jump (ts := ts) j args, _, pubEnv, blkPub, hchk, _, vs, pv, hm, benv, ls₁, ls₂, hls,
      _, _, m, tr_src, hQ, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hl₁ : lookupL ls₁ ts j with
    | none => rw [hl₁] at hw; exact False.elim hw
    | some J₁ =>
      rw [hl₁] at hw
      cases hda : denoteArgs vs args with
      | none => rw [hda] at hw; exact False.elim hw
      | some args' =>
        rw [hda] at hw
        obtain ⟨J₂, body, bPlan, bMask, pAmb, bpGrp, pvA, vsA, benvG,
            hl₂, hres, hmask, hmA, hstep⟩ := hls.resolve j hl₁
        rw [hl₂]; dsimp only [checkPubTFlat] at hchk; rw [← hmask] at hchk
        dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
        refine hstep (vals args') m tr_src hw (pushJumpPubVals pv args bMask pvA)
          (hm.pushJump bMask hmA hchk hda) ?_ ?_
        · intro r Δ_rem out htr hret
          exact hQ r Δ_rem ⟨collectMaskedJumpVals pv args bMask ++ out.ssaLog, out.retVals⟩
            (.jump hres htr) hret
        · intro g cs ys Δ_rem out htr
          exact hX g cs ys Δ_rem ⟨collectMaskedJumpVals pv args bMask ++ out.ssaLog, out.retVals⟩
            (.jump hres htr)
  | .ret vsRet, _, pubEnv, _, _, hopt, vs, pv, hm, benv, _, _, _,
      _, _, m, tr_src, hQ, _, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArgs vs vsRet with
    | none => rw [hda] at hw; exact False.elim hw
    | some vsRet' =>
      rw [hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
      dsimp only [publicReturnMaskAux, optMaskLe] at hopt
      have hproj : projectRetList retMask (evalPublicRetArgs pubEnv pv vsRet) =
            maskReturnTuple retMask (vals vsRet') := by
        rw [evalPublicRetArgs_eq_maskRuntimeRets hm hda]
        exact projectRetList_maskRuntimeRets vsRet (vals vsRet') hopt
      exact ⟨hQ (vals vsRet') [.retFn] ⟨[], evalPublicRetArgs pubEnv pv vsRet⟩ .ret hproj, hw⟩
  | .exit f args, _, _, _, _, _, vs, _, _, _, _, _, _,
      _, _, m, tr_src, _, hX, hw => by
    dsimp only [denote] at hw ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at hw; exact False.elim hw
    | some args' =>
      rw [hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
      exact ⟨hX f _ (vals args') [.exitFn f] ⟨[], []⟩ .exit, hw⟩
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw => hw
  | .group (sig := sig) bodies k, plan, pubEnv, blkPub, hchk, hopt, vs, pv, hm, benv,
      ls₁, ls₂, hls, Q₀, X₀, m, tr_src, hQ, hX, hw => by
    dsimp only [denote, wpGen] at hw ⊢
    intro Js₂ hcl₂
    have hv := unpackGroupPlan_valid hchk
    let masks := (unpackGroupPlan sig plan).1
    let bsPlan := (unpackGroupPlan sig plan).2.1
    let kPlan := (unpackGroupPlan sig plan).2.2
    have hopt_pair :
        optMaskLe retMask
          (publicReturnMaskAux.publicReturnMaskBlocks pubEnv (pushTypes masks blkPub)
            masks bodies bsPlan) ∧
        optMaskLe retMask (publicReturnMaskAux pubEnv (pushTypes masks blkPub) k kPlan) :=
      optMaskLe_merge (by simpa only [publicReturnMaskAux] using hopt)
    let grpLayer : GroupLayer rs := ⟨sig, bodies, bsPlan, masks, pubEnv, blkPub, pv⟩
    let Js₁ := buildGroupJs₁ (ReconOblig prof retMask P_ret P_exit)
      pubEnv (pushTypes masks blkPub) vs (.cons grpLayer benv) bodies bsPlan masks Js₂
    have hls' : ReconLabelInv prof retMask P_ret P_exit (.cons grpLayer benv)
        (pushTypes masks blkPub) (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) :=
      .layer hv.1 hv.2.1 hm
        (buildGroupJs₁_lookup (ReconOblig prof retMask P_ret P_exit)
          pubEnv (pushTypes masks blkPub) vs (.cons grpLayer benv) bodies bsPlan masks Js₂) hls
    have hcl₁ : ClosedG (ObsSem.ctDefault prof) Γ Q₀ X₀
        (denoteB Val (ContG LeakTrace) bodies vs (pushTup Js₁ ls₁)) Js₁ :=
      wpCt_traceRecon_of_denoteB prof hΓ retMask P_ret P_exit Q₀ X₀
        pubEnv (pushTypes masks blkPub) vs (.cons grpLayer benv)
        (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) hls' bodies bsPlan masks Js₂
        hv.1 hv.2.1 hopt_pair.1 hcl₂
    exact wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
      k kPlan pubEnv (pushTypes masks blkPub) hv.2.2 hopt_pair.2 vs pv hm
      (.cons grpLayer benv) (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) hls' Q₀ X₀ m tr_src
      (fun r Δ_rem out htr hret => hQ r Δ_rem out (.group htr) hret)
      (fun g cs ys Δ_rem out htr => hX g cs ys Δ_rem out (.group htr)) (hw Js₁ hcl₁)
private theorem wpCt_traceRecon_of_denoteB (prof : DoitProfile)
    {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf) {rs : List Ty}
    (retMask : List Bool)
    (P_ret : Tup Val rs → LeakTrace → Prop)
    (P_exit : Sym → (cs : List Ty) → Tup Val cs → LeakTrace → Prop)
    (Q₀ : PostG LeakTrace rs) (X₀ : XPostG LeakTrace)
    (pubAmb : List Bool) (blkPubGrp : List (List Bool))
    (vsAmb : List ((t : Ty) × Val t)) (benvGrp : BlockSyntaxEnv rs)
    (ls₁Grp ls₂Grp : List ((ts : List Ty) × ContG LeakTrace ts))
    (hlsGrp : ReconLabelInv prof retMask P_ret P_exit benvGrp blkPubGrp ls₁Grp ls₂Grp) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (bp : PubPlanB) →
    (ms : List (List Bool)) → (Js₂ : Tup (ContG LeakTrace) sig) →
    ms.length = sig.length →
    checkPubTBlocks pubAmb blkPubGrp ms bodies bp = true →
    optMaskLe retMask
      (publicReturnMaskAux.publicReturnMaskBlocks pubAmb blkPubGrp ms bodies bp) →
    ClosedG (ObsSem.ctDefault prof) Γ
      (fun r m' w => P_ret r w ∧ Q₀ r m' w)
      (fun g cs ys m' w => P_exit g cs ys w ∧ X₀ g cs ys m' w)
      (denoteB Val (ContG LeakTrace) bodies vsAmb ls₂Grp) Js₂ →
    ClosedG (ObsSem.ctDefault prof) Γ Q₀ X₀
      (denoteB Val (ContG LeakTrace) bodies vsAmb ls₁Grp)
      (buildGroupJs₁ (ReconOblig prof retMask P_ret P_exit)
        pubAmb blkPubGrp vsAmb benvGrp bodies bp ms Js₂)
  | [], .nil, _, _, (), _, _, _, _ => trivial
  | ts :: sig, .cons body bs, bp, ms, (J₂, Js₂), hlen, hchkB, hoptB, ⟨hhead₂, htail₂⟩ => by
    cases ms with
    | nil => cases hlen
    | cons m₀ msTail =>
      cases bp with
      | nil => nomatch hchkB
      | cons bp₀ bpTail =>
        unfold checkPubTBlocks at hchkB; simp only [Bool.and_eq_true] at hchkB
        dsimp only [publicReturnMaskAux.publicReturnMaskBlocks] at hoptB
        obtain ⟨hoptHead, hoptTail⟩ := optMaskLe_merge hoptB
        refine ⟨?_, wpCt_traceRecon_of_denoteB prof hΓ retMask P_ret P_exit Q₀ X₀
          pubAmb blkPubGrp vsAmb benvGrp ls₁Grp ls₂Grp hlsGrp bs bpTail msTail Js₂
          (Nat.succ.inj hlen) hchkB.2 hoptTail htail₂⟩
        intro xs m' tr_src hw_b pvIn hmIn hQb hXb
        exact hhead₂ xs m' tr_src
          (wpCt_traceRecon_of_denote prof hΓ retMask P_ret P_exit
            body bp₀ (pushMask ts m₀ pubAmb) blkPubGrp hchkB.1 hoptHead
            (pushTup xs vsAmb) pvIn hmIn benvGrp ls₁Grp ls₂Grp hlsGrp Q₀ X₀ m' tr_src
            hQb hXb hw_b)
end

/-- **Core Soundness of Static `PublicFlow` Analysis (`PublicFlow.sound`)**:
For every well-formed `f : Func as rs` and `CtWf` environment `Γ`, executing `f` under `Func.wpCt`
from `[]` guarantees that the emitted `LeakTrace` `Δ_src` uniquely determines:
1. the full chronological sequence `(reconstructPublic prof f Δ_src).ssaLog` of statically-public
   SSA values bound anywhere along the execution (`TraceRecon`), and
2. every return value marked public by `publicReturnMask f`:
   `projectRetList (publicReturnMask f) (reconstructPublic prof f Δ_src).retVals =
      maskReturnTuple (publicReturnMask f) r`. -/
theorem PublicFlow.sound (prof : DoitProfile) {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs : Tup Val as} {m : Mem 64}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (hwp : f.wpCt prof Γ xs m [] Q X) :
    f.wpCt prof Γ xs m []
      (fun r m' Δ_src =>
        (∃ out, TraceRecon prof (initPubEnv as) [] (reifyFunc f)
          (inferPublicPlan as (reifyFunc f)) (initPubValEnv as) .nil Δ_src out ∧
          reconstructPublic prof f Δ_src = out) ∧
        projectRetList (publicReturnMask f) (reconstructPublic prof f Δ_src).retVals =
          maskReturnTuple (publicReturnMask f) r ∧
        Q r m' Δ_src)
      (fun g cs ys m' Δ_src =>
        (∃ out, TraceRecon prof (initPubEnv as) [] (reifyFunc f)
          (inferPublicPlan as (reifyFunc f)) (initPubValEnv as) .nil Δ_src out ∧
          reconstructPublic prof f Δ_src = out) ∧
        X g cs ys m' Δ_src) := by
  rw [← Func.renorm_wpCt_iff prof hf] at hwp ⊢
  let tf := reifyFunc f
  let plan := inferPublicPlan as tf
  let retMask := publicReturnMask f
  have hchk : checkPubTFlat (initPubEnv as) [] tf plan = true := inferPublicPlan_valid as tf
  have hopt : optMaskLe retMask (publicReturnMaskAux (initPubEnv as) [] tf plan) := by
    dsimp only [retMask, publicReturnMask, tf, plan]
    cases publicReturnMaskAux (initPubEnv as) [] (reifyFunc f) (inferPublicPlan as (reifyFunc f))
    · trivial
    · exact maskLe_refl _
  have h := wpCt_traceRecon_of_denote prof hΓ retMask
    (fun r Δ_src =>
      (∃ out, TraceRecon prof (initPubEnv as) [] tf plan (initPubValEnv as) .nil Δ_src out ∧
        reconstructPublic prof f Δ_src = out) ∧
      projectRetList retMask (reconstructPublic prof f Δ_src).retVals = maskReturnTuple retMask r)
    (fun _ _ _ Δ_src =>
      ∃ out, TraceRecon prof (initPubEnv as) [] tf plan (initPubValEnv as) .nil Δ_src out ∧
        reconstructPublic prof f Δ_src = out)
    tf plan (initPubEnv as) [] hchk hopt (pushTup xs []) (initPubValEnv as)
    (EnvMatchesPub.init as xs) .nil [] [] .nil Q X m []
    (fun r Δ_rem out htr hproj => by
      simp only [List.nil_append]
      have hspec := reconstructPublic_spec f htr
      exact ⟨⟨out, htr, hspec⟩, hspec.symm ▸ hproj⟩)
    (fun _ _ _ Δ_rem out htr => by
      simp only [List.nil_append]
      exact ⟨out, htr, reconstructPublic_spec f htr⟩)
    hwp
  exact wpGen_mono (ObsSem.ctDefault_mono prof) Γ
    (fun _ _ _ ⟨⟨h1, h2⟩, hq⟩ => ⟨h1, h2, hq⟩)
    (fun _ _ _ _ _ ⟨h1, hx⟩ => ⟨h1, hx⟩) _ m [] h
/-- **Two-Run Uniqueness Corollary (`PublicFlow.sound_two_runs`)**:
If two executions of `f` (under arbitrary secret inputs `(xs₁, m₁)` and `(xs₂, m₂)`) emit the same
`LeakTrace` `Δ`, then both executions agree on every statically-public return value
(`maskReturnTuple (publicReturnMask f) r₁ = maskReturnTuple (publicReturnMask f) r₂`) and share the
exact same trace-reconstructed public SSA binding log `(reconstructPublic prof f Δ).ssaLog`. -/
theorem PublicFlow.sound_two_runs (prof : DoitProfile) {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs₁ xs₂ : Tup Val as} {m₁ m₂ : Mem 64}
    {Q₁ Q₂ : PostG LeakTrace rs} {X₁ X₂ : XPostG LeakTrace}
    (hwp₁ : f.wpCt prof Γ xs₁ m₁ [] Q₁ X₁)
    (hwp₂ : f.wpCt prof Γ xs₂ m₂ [] Q₂ X₂) :
    f.wpCt prof Γ xs₁ m₁ []
      (fun r₁ m₁' Δ₁ =>
        Q₁ r₁ m₁' Δ₁ ∧
        f.wpCt prof Γ xs₂ m₂ []
          (fun r₂ m₂' Δ₂ =>
            Q₂ r₂ m₂' Δ₂ ∧
            (Δ₁ = Δ₂ →
              maskReturnTuple (publicReturnMask f) r₁ =
              maskReturnTuple (publicReturnMask f) r₂))
          X₂)
      X₁ := by
  have hs₁ := PublicFlow.sound prof hΓ hf hwp₁
  have hs₂ := PublicFlow.sound prof hΓ hf hwp₂
  refine Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
    (fun _ _ _ _ _ _ _ _ h => h) hf ?_ (fun _ _ _ _ _ h => h.2) hs₁
  rintro r₁ m₁' Δ₁ ⟨_, hret₁, hq₁⟩
  refine ⟨hq₁, Func.wpGen_conseq (ObsSem.ctDefault_mono prof)
    (fun _ _ _ _ _ _ _ _ h => h) hf ?_ (fun _ _ _ _ _ h => h.2) hs₂⟩
  rintro r₂ m₂' Δ₂ ⟨_, hret₂, hq₂⟩
  refine ⟨hq₂, fun heq => ?_⟩
  subst heq
  exact hret₁.symm.trans hret₂
end LeanQbe.T.CT
end
