/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Fuse
public import LeanQbe.T.FastInterp.SlotAllocCopyProp
public import LeanQbe.T.FastInterp.SlotAllocHeuristics

/-!
# Verified Bytecode Liveness Slot-Coloring & Copy/`zext` Coalescing (`FastInterp.SlotAlloc`)

Implements `slotAlloc : Prog → Prog`, a post-compile bytecode register-allocation and copy/`zext`
coalescing pass intended to compose BEFORE `FastInterp.fuse` (`fuse (slotAlloc P)`), delegating
shared untrusted graph-coloring & coalescing heuristics to `FastInterp.SlotAllocHeuristics` and
validating every per-function result with the trusted Boolean validator `checkFnSlotAlloc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Trusted Boolean Validator (`checkFnSlotAlloc`) -/

/-- Candidate per-function slot-allocation result (before validation). -/
public abbrev AllocOut := AllocOutGen Instr

/-- Trusted Boolean validator for a per-function slot allocation `(newNumSlots, cmap, pre, pcMap)`.
Guarantees entry-arg preservation, slot bounds, `Instr.wf`, copy-elimination soundness, and
live-slot simulation across every control-flow edge. -/
@[expose] public def checkFnSlotAlloc (fns : Array FnInfo) (fn : FnInfo) (newNumSlots : UInt16)
    (slice : Array Instr) (liveIn : Array (Array Bool)) (cmap : Array (Array Slot))
    (pre : Array Instr) (pcMap : Array Nat) : Bool :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let ns' := newNumSlots.toNat
  let entry := fn.entry.toNat
  let fn' : FnInfo := { fn with numSlots := newNumSlots }
  0 < n &&
  0 < pre.size &&
  fn.arity.toNat ≤ ns' &&
  pcMap.size == n &&
  cmap.size == n &&
  pcMap.getD 0 0 == 0 &&
  isTerm (pre.getD (pre.size - 1) .trap) &&
  allBelow n (fun k =>
    let row := cmap.getD k #[]
    let lrow := liveIn.getD k #[]
    pcMap.getD k 0 < pre.size &&
    row.size == ns &&
    allBelow ns fun v =>
      if lrow.getD v false then (row.getD v 0).toNat < ns' else true) &&
  allBelow ns (fun v =>
    if (liveIn.getD 0 #[]).getD v false then
      v < fn.arity.toNat && ((cmap.getD 0 #[]).getD v 0).toNat == v
    else true) &&
  allBelow pre.size (fun j =>
    let ins' := pre.getD j .trap
    ins'.wf fns fn' &&
    match instrTgt? ins' with
    | none => true
    | some tgt => entry ≤ tgt.toNat && tgt.toNat - entry < n) &&
  allBelow n (checkSlotInst fns fn fn' slice pre liveIn cmap pcMap)

/-! ## 2. `FastInterp.Instr` Heuristic Adapter & Instantiation (Non-`@[expose]`) -/

public section

/-- Collect slot indices read by `ins` (small list for weight accounting). -/
def instrUses (fns : Array FnInfo) (caller : FnInfo) (ins : Instr) : List Nat :=
  match ins with
  | .addM _ a b _ | .subM _ a b _ | .mulM _ a b _
  | .and _ a b | .or _ a b | .xor _ a b
  | .shlM _ a b _ _ | .lshr _ a b _ | .ashr _ a b _ _
  | .rotl _ a b _ _ | .rotr _ a b _ _ | .cmp _ _ a b _
  | .umulw _ _ a b _ _ | .smulw _ _ a b _ _ _
  | .udiv _ a b | .sdiv _ a b _ _ | .urem _ a b | .srem _ a b _ _
  | .udiv0 _ a b | .sdiv0 _ a b _ _
  | .st1 a b | .st2 a b | .st4 a b | .st8 a b
  | .ld4x _ a b _ _ | .ld1x _ a b _ _ | .ld8x _ a b _ _ | .st8d a b _ | .st4d a b _ | .st1d a b _
  | .jeq a b _ | .jne a b _ | .jult a b _ | .juge a b _
  | .jvgt a b _ | .jvge a b _ | .incjlt a b _ =>
    [a.toNat, b.toNat]
  | .negM _ a _ | .notM _ a _ | .addI _ a _ _ | .subI _ a _ _ | .mulI _ a _ _
  | .andI _ a _ | .orI _ a _ | .xorI _ a _ | .shlI _ a _ _ | .lshrI _ a _
  | .ashrI _ a _ _ _ | .rotlI _ a _ _ _ | .rotrI _ a _ _ _ | .mov _ a
  | .cmpI _ _ a _ _ | .zext _ a | .sext _ a _ _ | .trunc _ a _
  | .clz _ a _ | .ctz _ a _ | .popcnt _ a | .bswap _ a _
  | .ld1 _ a _ | .ld2 _ a _ | .ld4 _ a _ | .ld8 _ a _ | .ldBool _ a
  | .ld8d _ a _ _ | .ld4d _ a _ _ | .ld1d _ a _ _ | .jnz a _ | .jeqI a _ _ | .jneI a _ _
  | .jtst a _ _ | .jntst a _ _ | .jsgt8 a _ | .jslt8 a _ =>
    [a.toNat]
  | .select _ c a b => [c.toNat, a.toNat, b.toNat]
  | .addc _ _ a b c _ _ | .subb _ _ a b c _
  | .st4x a b c _ | .st1x a b c _ | .st8x a b c _ => [a.toNat, b.toNat, c.toNat]
  | .movI _ _ | .stackAddr _ _ | .jmp _ | .trap => []
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => []
    | some callee => (List.range callee.arity.toNat).map (argBase.toNat + ·)
  | .callTable _ idxSlot argBase _ arity _ =>
    idxSlot.toNat :: (List.range arity.toNat).map (argBase.toNat + ·)
  | .ret resBase => (List.range caller.retCount.toNat).map (resBase.toNat + ·)

abbrev FoldKind := FoldKindGen Instr
abbrev VirtPlan := VirtPlanGen Instr

private def specializeFIInstr (slice : Array Instr) (isJumpTgt : Array Bool) (k : Nat)
    (vcf : Slot → Option UInt64) (ins : Instr) : FoldKind :=
  let n := slice.size
  let noCmpSpec : Bool :=
    match ins with
    | .cmp o d _ _ _ =>
      k + 1 < n && !(isJumpTgt.getD (k + 1) false) &&
      (o == 2 || o == 3 || o == 4 || o == 5) &&
      match slice.getD (k + 1) .trap with | .jnz c' _ => c' == d | _ => false
    | _ => false
  match ins with
  | .addM d a b m =>
    if let some imm := vcf b then .foldSpec (.addI d a imm m)
    else if let some imm := vcf a then .foldSpec (.addI d b imm m)
    else .keep
  | .subM d a b m =>
    if let some imm := vcf b then .foldSpec (.subI d a imm m)
    else if vcf a == some 0 then .foldSpec (.negM d b m)
    else .keep
  | .mulM d a b m =>
    if let some imm := vcf b then .foldSpec (.mulI d a imm m)
    else if let some imm := vcf a then .foldSpec (.mulI d b imm m)
    else .keep
  | .and d a b =>
    if let some imm := vcf b then .foldSpec (.andI d a imm)
    else if let some imm := vcf a then .foldSpec (.andI d b imm)
    else .keep
  | .or d a b =>
    if let some imm := vcf b then .foldSpec (.orI d a imm)
    else if let some imm := vcf a then .foldSpec (.orI d b imm)
    else .keep
  | .xor d a b =>
    if let some imm := vcf b then .foldSpec (.xorI d a imm)
    else if let some imm := vcf a then .foldSpec (.xorI d b imm)
    else .keep
  | .shlM d a b nb m =>
    if nb > 0 then
      match vcf b with
      | some y =>
        let amt := (y % nb.toUInt64).toNat
        if amt < 64 then .foldSpec (.shlI d a (UInt8.ofNat amt) m) else .keep
      | none => .keep
    else .keep
  | .lshr d a b nb =>
    if nb > 0 then
      match vcf b with
      | some y =>
        let amt := (y % nb.toUInt64).toNat
        if amt < 64 then .foldSpec (.lshrI d a (UInt8.ofNat amt)) else .keep
      | none => .keep
    else .keep
  | .cmp o d a b sh =>
    if !noCmpSpec && o.toNat < 10 && sh.toNat < 64 then
      if let some imm := vcf b then .foldSpec (.cmpI o d a imm sh)
      else if let some imm := vcf a then .foldSpec (.cmpI (swapCmpCode o) d b imm sh)
      else .keep
    else .keep
  | .select d c a b =>
    match vcf c with
    | some cv => .foldSpec (.mov d (if cv != 0 then a else b))
    | none => .keep
  | .jeq a b tgt =>
    if let some imm := vcf b then .foldSpec (.jeqI a imm tgt)
    else if let some imm := vcf a then .foldSpec (.jeqI b imm tgt)
    else .keep
  | .jne a b tgt =>
    if let some imm := vcf b then .foldSpec (.jneI a imm tgt)
    else if let some imm := vcf a then .foldSpec (.jneI b imm tgt)
    else .keep
  | _ => .keep

private def fiSlotHeuristicOps : SlotHeuristicOps Instr where
  trapIns := .trap
  instrTgt? := instrTgt?
  instrSuccs := instrSuccs
  isDefSlot := isDefSlot
  instrDef0? := instrDef0?
  instrDef1? := instrDef1?
  instrUses := instrUses
  forEachUse := forEachUse
  callSliceInfo? fns ins :=
    match ins with
    | .call fnIdx argBase retBase =>
      (fns[fnIdx.toNat]?).map fun c => (c.arity.toNat, argBase, c.retCount.toNat, retBase)
    | .callTable _ _ argBase retBase arity retCount =>
      some (arity.toNat, argBase, retCount.toNat, retCount |> fun _ => retBase)
    | _ => none
  isRet? := fun | .ret rb => some rb | _ => none
  isCopyZext? := fun
    | .mov d a => some (d, a, false)
    | .zext d a => some (d, a, true)
    | _ => none
  isIncjltPair? := fun | .incjlt i lim _ => some (i, lim) | _ => none
  isAddI64? := fun
    | .addI u i imm m0 => if m0 == fullMask64 then some (u, i, imm) else none
    | _ => none
  isCmpAny := fun | .cmp .. => true | _ => false
  isShlI2_64? := fun
    | .shlI t u' 2 m1 => if m1 == fullMask64 then some (t, u') else none
    | _ => none
  isAddMOp := fun | .addM .. => true | _ => false
  isLd4OrSt4 := fun | .ld4 .. | .st4 .. => true | _ => false
  isLd1OrSt1 := fun | .ld1 .. | .st1 .. => true | _ => false
  isFuseSetupOp := fun | .addI .. | .shlI .. | .addM .. | .andI .. => true | _ => false
  isFuseRootOp := fun
    | .st4 .. | .st1 .. | .st8 .. | .ld4 .. | .ld1 .. | .ld8 .. | .jnz .. => true
    | _ => false
  mkMovI := .movI
  isMovI? := fun | .movI d0 imm => some (d0, imm) | _ => none
  mkJmp := .jmp
  isJmp := fun | .jmp _ => true | _ => false
  spGet := spGet
  nextOutVCSp := nextOutVCSp
  meetVCSp := meetVCSp
  constBranchDir := constBranchDir
  evalConstInstr := evalConstInstr
  specializeInstr := specializeFIInstr
  remapSlots := remapSlots
  slotReqOf := slotReqOf
  copyPropCert3 fns fn fn' slice out0 liveIn cmap pm0 :=
    let c := computeCopyPropCert fns fn fn' slice out0 liveIn cmap pm0
    (c.reach, c.pConst, c.pEq)
  checkFnSlotAlloc := checkFnSlotAlloc

def computePcWeights (entry : Nat) (slice : Array Instr) : Array Nat :=
  computePcWeightsGen fiSlotHeuristicOps entry slice

def buildWebs (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : WebInfo :=
  buildWebsGen fiSlotHeuristicOps fns fn slice liveIn

def buildGraph (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (wi : WebInfo) (pcWeights : Array Nat) : GraphData :=
  buildGraphGen fiSlotHeuristicOps fns fn slice liveIn wi pcWeights

def virtReads (fns : Array FnInfo) (fn : FnInfo) (ins : Instr) (fk : FoldKind) (u : Nat) : Bool :=
  virtReadsGen fiSlotHeuristicOps fns fn ins fk u

def adjustFuseRootSp (slice : Array Instr) (isJumpTgt : Array Bool)
    (vcSparse : Array (Array (Nat × UInt64))) (sd0 : Nat) (imm : UInt64) (m : Nat) : Nat :=
  adjustFuseRootSpGen fiSlotHeuristicOps slice isJumpTgt vcSparse sd0 imm m

def analyzeVirtCopyProp (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (pcWeights : Array Nat) (allowSinking : Bool) : VirtPlan :=
  analyzeVirtCopyPropGen fiSlotHeuristicOps fns fn slice liveIn pcWeights allowSinking

def computeUnitConsts (fns : Array FnInfo) (slice : Array Instr) (wi : WebInfo) (gd : GraphData)
    (cr : CoalResult) (units : Array ColorUnit) (vp : VirtPlan) : Array (Option UInt64) :=
  computeUnitConstsGen fiSlotHeuristicOps fns slice wi gd cr units vp

def allocFnWithPlan (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (wi : WebInfo) (gd : GraphData)
    (vp? : Option VirtPlan) (pcWeights : Array Nat)
    (useCopyProp useConstPool allowSinking preferHintsFirst : Bool)
    (allowMulti allowFixedSlice : Bool) (kLim : Nat) : Option AllocOut :=
  allocFnWithPlanGen fiSlotHeuristicOps fns fn slice liveIn wi gd vp? pcWeights
    useCopyProp useConstPool allowSinking preferHintsFirst allowMulti allowFixedSlice kLim

def allocFnWith (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (wi : WebInfo) (gd : GraphData)
    (useCopyProp useConstPool allowSinking preferHintsFirst : Bool)
    (allowMulti allowFixedSlice : Bool) (kLim : Nat) : Option AllocOut :=
  allocFnWithPlan fns fn slice liveIn wi gd none #[]
    useCopyProp useConstPool allowSinking preferHintsFirst allowMulti allowFixedSlice kLim

def allocFn (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Option AllocOut :=
  allocFnGen fiSlotHeuristicOps fns fn slice liveIn

end

/-! ## 3. Whole-Program Validated Pass (`slotAlloc`) -/

@[expose] public section

/-- Per-function validated slot-allocation result (keeps only compact emission arrays). -/
structure FnSlotBuild where
  fn : FnInfo
  newNumSlots : UInt16
  pre : Array Instr
  pcMap : Array Nat

/-- Identity fallback candidate for a single function `fn` (preserves slots and code verbatim). -/
def identityAlloc (fn : FnInfo) (slice : Array Instr) : AllocOut :=
  let idRow := (Array.range fn.numSlots.toNat).map UInt16.ofNat
  ⟨fn.numSlots, Array.replicate slice.size idRow, slice, Array.range slice.size⟩

/-- Select and validate the per-function slot allocation candidate (falling back to
`identityAlloc` if the heuristic fails validation). -/
def chooseSlotFn (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Option (AllocOut × Bool) :=
  let fallback : Option (AllocOut × Bool) :=
    let idOut := identityAlloc fn slice
    if checkFnSlotAlloc fns fn idOut.newNumSlots slice liveIn idOut.cmap idOut.pre idOut.pcMap then
      some (idOut, false)
    else none
  match allocFn fns fn slice liveIn with
  | some out =>
    if checkFnSlotAlloc fns fn out.newNumSlots slice liveIn out.cmap out.pre out.pcMap then
      let chg := out.pre.size < slice.size || out.newNumSlots < fn.numSlots || out.pre != slice
      some (out, chg)
    else fallback
  | none => fallback

/-- Validate and select per-function slot allocation with per-function fail-safe fallback. -/
def buildAllSlotFns (P : Prog) (i : Nat) (acc : Array FnSlotBuild) (tot : Nat)
    (anyChanged : Bool) : Option (Array FnSlotBuild × Nat) :=
  if h : i < P.fns.size then
    let fn := P.fns[i]
    let slice := extractSlice P.code fn
    let liveIn := computeLiveHints P.fns fn slice
    if !(checkFnLive P.fns fn slice liveIn) then none
    else
      match chooseSlotFn P.fns fn slice liveIn with
      | none => none
      | some (out, chg) =>
        buildAllSlotFns P (i + 1)
          (acc.push ⟨fn, out.newNumSlots, out.pre, out.pcMap⟩)
          (tot + out.pre.size) (anyChanged || chg)
  else
    if anyChanged && tot < 2 ^ 32 then some (acc, tot) else none
  termination_by P.fns.size - i

/-- Emit target-remapped global bytecode and updated `FnInfo` table (with shrunk `numSlots`). -/
def emitAllSlotFns (fnNames : Array String) (builds : Array FnSlotBuild) (i newEntry : Nat)
    (codeAcc : Array Instr) (fnsAcc : Array FnInfo)
    (callTables : Array (Array UInt32) := #[]) : Prog :=
  if h : i < builds.size then
    let b := builds[i]
    let remapped := b.pre.map (remapInstr b.pcMap b.fn.entry.toNat newEntry)
    let fn' : FnInfo := {
      entry := UInt32.ofNat newEntry
      codeLen := UInt32.ofNat b.pre.size
      arity := b.fn.arity
      retCount := b.fn.retCount
      numSlots := b.newNumSlots
    }
    emitAllSlotFns fnNames builds (i + 1) (newEntry + b.pre.size)
      (codeAcc ++ remapped) (fnsAcc.push fn') callTables
  else
    { code := codeAcc, fns := fnsAcc, fnNames := fnNames, callTables := callTables }
  termination_by builds.size - i

/-- Post-compile verified bytecode liveness slot-coloring & copy/`zext` coalescing pass.
Composes cleanly before `FastInterp.fuse` (`fuse (slotAlloc P)`). Returns `P` unchanged if
`P` is not well-formed/closed, validation fails, or no function improves. -/
def slotAlloc (P : Prog) : Prog :=
  if !P.wf || !progClosed P || P.fns.size == 0 then P
  else
    match buildAllSlotFns P 0 #[] 0 false with
    | none => P
    | some (builds, _) =>
      Prog.copyStackMeta P (emitAllSlotFns P.fnNames builds 0 0 #[] #[] P.callTables)

end

end LeanQbe.T.FastInterp
