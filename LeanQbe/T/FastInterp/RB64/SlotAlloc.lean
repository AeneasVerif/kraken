/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.SlotAllocCopyProp
public import LeanQbe.T.FastInterp.SlotAllocHeuristics

/-!
# Native RB64 Verified Slot Allocation & Copy/Const Propagation (`RB64.SlotAlloc`)

A7-clean, M1-clean (`0` proof imports, `0` `FastInterp.Instr`/`CallBank` imports) native port of
bytecode liveness slot-coloring, copy coalescing, constant propagation, and `movi` sinking onto
`RB64.Prog`, delegating shared untrusted graph-coloring heuristics to
`FastInterp.SlotAllocHeuristics`:
* Trusted local Boolean validator (`checkFnSlotAlloc`, `@[expose]`) verifying entry-arg identity,
  slot bounds, `Instr.wf`, target bounds, and `checkSlotInst` (`checkFnCopyProp`).
* Untrusted per-function heuristics (`computePcWeights`, `buildWebs`, `buildGraph`,
  `analyzeVirtCopyProp`, `allocFn`) kept non-`@[expose]` in `public section` so public `.olean`
  stays `< 2.0 MB` (`A8`) while matching `FastInterp.slotAllocPar (R.toFI)` bit-for-bit across all
  9/9 corpus modules.
* Validated whole-program sequential (`slotAlloc`) and certified LPT-parallel (`slotAllocPar`)
  drivers emitting through the shared `emitAllSlices` builder from `RB64.Live`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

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

/-! ## 2. `RB64.Instr` Heuristic Adapter & Instantiation (Non-`@[expose]`) -/

private def isRet? : Instr → Option Slot
  | .core (.bret resBase) => some resBase
  | _ => none

private def isAddMOp : Instr → Bool
  | .core (.add ..) | .core (.addzw ..) => true
  | _ => false

private def isLd4OrSt4 : Instr → Bool
  | .core (.lwu _ _ disp) | .core (.sw _ _ disp) => disp == 0
  | _ => false

private def isLd1OrSt1 : Instr → Bool
  | .core (.lbu _ _ disp) | .core (.sb _ _ disp) => disp == 0
  | _ => false

private def isFuseSetupOp : Instr → Bool
  | .core (.addi ..) | .core (.addizw ..) | .core (.slli ..) | .core (.sllizw ..)
  | .core (.add ..) | .core (.addzw ..) | .core (.andi ..) => true
  | _ => false

private def isFuseRootOp : Instr → Bool
  | .core (.sw _ _ disp) | .core (.sb _ _ disp) | .core (.sd _ _ disp)
  | .core (.lwu _ _ disp) | .core (.lbu _ _ disp) | .core (.ld _ _ disp) => disp == 0
  | .core (.bnez ..) => true
  | _ => false

abbrev FoldKind := FoldKindGen Instr
abbrev VirtPlan := VirtPlanGen Instr

private def specializeCoreOp (vcf : Slot → Option UInt64) (c : CoreOp) : FoldKind :=
  match c with
  | .add d a b =>
    if let some imm := vcf b then .foldSpec (.core (.addi d a imm))
    else if let some imm := vcf a then .foldSpec (.core (.addi d b imm))
    else .keep
  | .addzw d a b =>
    if let some imm := vcf b then .foldSpec (.core (.addizw d a imm))
    else if let some imm := vcf a then .foldSpec (.core (.addizw d b imm))
    else .keep
  | .sub d a b =>
    if let some imm := vcf b then .foldSpec (.opt (.subi d a imm))
    else if vcf a == some 0 then .foldSpec (.core (.neg d b))
    else .keep
  | .subzw d a b =>
    if let some imm := vcf b then .foldSpec (.opt (.subizw d a imm))
    else if vcf a == some 0 then .foldSpec (.opt (.negzw d b))
    else .keep
  | .mul d a b =>
    if let some imm := vcf b then .foldSpec (.opt (.muli d a imm))
    else if let some imm := vcf a then .foldSpec (.opt (.muli d b imm))
    else .keep
  | .mulzw d a b =>
    if let some imm := vcf b then .foldSpec (.opt (.mulizw d a imm))
    else if let some imm := vcf a then .foldSpec (.opt (.mulizw d b imm))
    else .keep
  | .and d a b =>
    if let some imm := vcf b then .foldSpec (.core (.andi d a imm))
    else if let some imm := vcf a then .foldSpec (.core (.andi d b imm))
    else .keep
  | .or d a b =>
    if let some imm := vcf b then .foldSpec (.core (.ori d a imm))
    else if let some imm := vcf a then .foldSpec (.core (.ori d b imm))
    else .keep
  | .xor d a b =>
    if let some imm := vcf b then .foldSpec (.core (.xori d a imm))
    else if let some imm := vcf a then .foldSpec (.core (.xori d b imm))
    else .keep
  | .sll d a b =>
    match vcf b with
    | some y =>
      let amt := (y &&& 63).toNat
      .foldSpec (.core (.slli d a (UInt8.ofNat amt)))
    | none => .keep
  | .sllzw d a b =>
    match vcf b with
    | some y =>
      let amt := (y &&& 31).toNat
      .foldSpec (.core (.sllizw d a (UInt8.ofNat amt)))
    | none => .keep
  | .srl d a b =>
    match vcf b with
    | some y =>
      let amt := (y &&& 63).toNat
      .foldSpec (.core (.srli d a (UInt8.ofNat amt)))
    | none => .keep
  | .srlzw d a b =>
    match vcf b with
    | some y =>
      let amt := (y &&& 31).toNat
      .foldSpec (.core (.srli d a (UInt8.ofNat amt)))
    | none => .keep
  | .select d cond a b =>
    match vcf cond with
    | some cv => .foldSpec (.core (.mov d (if cv != 0 then a else b)))
    | none => .keep
  | .beq a b tgt =>
    let mk (x : Slot) (imm : UInt64) : Instr :=
      if imm == 0 then .core (.beqz x tgt) else .fbr (.jeqi x imm tgt)
    if let some imm := vcf b then .foldSpec (mk a imm)
    else if let some imm := vcf a then .foldSpec (mk b imm)
    else .keep
  | .bne a b tgt =>
    if let some imm := vcf b then .foldSpec (.fbr (.jnei a imm tgt))
    else if let some imm := vcf a then .foldSpec (.fbr (.jnei b imm tgt))
    else .keep
  | _ => .keep

private def specializeOptOp (vcf : Slot → Option UInt64) (noCmpSpec : Bool) (o : OptOp) :
    FoldKind :=
  match o with
  | .cmp code d a b w =>
    if !noCmpSpec && code.toNat < 10 then
      if let some imm := vcf b then .foldSpec (.opt (.cmpi code d a imm w))
      else if let some imm := vcf a then .foldSpec (.opt (.cmpi (swapCmpCode code) d b imm w))
      else .keep
    else .keep
  | _ => .keep

private def specializeRB64Instr (slice : Array Instr) (isJumpTgt : Array Bool) (k : Nat)
    (vcf : Slot → Option UInt64) (ins : Instr) : FoldKind :=
  let n := slice.size
  let noCmpSpec : Bool :=
    match ins with
    | .opt (.cmp o d _ _ _) =>
      k + 1 < n && !(isJumpTgt.getD (k + 1) false) &&
      (o == 2 || o == 3 || o == 4 || o == 5) &&
      match slice.getD (k + 1) .trap with | .core (.bnez c' _) => c' == d | _ => false
    | _ => false
  match ins with
  | .core c => specializeCoreOp vcf c
  | .opt o => specializeOptOp vcf noCmpSpec o
  | .amode _ => .keep
  | .fbr _ => .keep

private def rb64SlotHeuristicOps : SlotHeuristicOps Instr where
  trapIns := .trap
  instrTgt? := instrTgt?
  instrSuccs := instrSuccs
  isDefSlot := isDefSlot
  instrDef0? := instrDef0?
  instrDef1? := instrDef1?
  instrUses := instrUses
  forEachUse := forEachUse
  callSliceInfo? fns ins :=
    match instrCallInfo? ins with
    | some (fnIdx, argBase, retBase) =>
      (fns[fnIdx.toNat]?).map fun c => (c.arity.toNat, argBase, c.retCount.toNat, retBase)
    | none =>
      match instrCallTableInfo? ins with
      | some (_, _, argBase, retBase, arity, retCount) =>
        some (arity.toNat, argBase, retCount.toNat, retBase)
      | none =>
        match instrCallIndInfo? ins with
        | some (_, argBase, retBase, arity, retCount) =>
          some (arity.toNat, argBase, retCount.toNat, retBase)
        | none => none
  isRet? := isRet?
  isCopyZext? ins := (isCopyInstr ins).map fun (d, a) => (d, a, false)
  isIncjltPair? := fun | .fbr (.incjlt i lim _) => some (i, lim) | _ => none
  isAddI64? := fun | .core (.addi u i imm) => some (u, i, imm) | _ => none
  isCmpAny := fun | .opt (.cmp ..) => true | _ => false
  isShlI2_64? := fun | .core (.slli t u' 2) => some (t, u') | _ => none
  isAddMOp := isAddMOp
  isLd4OrSt4 := isLd4OrSt4
  isLd1OrSt1 := isLd1OrSt1
  isFuseSetupOp := isFuseSetupOp
  isFuseRootOp := isFuseRootOp
  mkMovI d imm := .core (.movi d imm)
  isMovI? := isMovI?
  mkJmp tgt := .core (.jmp tgt)
  isJmp ins := (isJmp? ins).isSome
  spGet := spGet
  nextOutVCSp := nextOutVCSp
  meetVCSp := meetVCSp
  constBranchDir := constBranchDir
  evalConstInstr := evalConstInstr
  specializeInstr := specializeRB64Instr
  remapSlots := remapSlots
  slotReqOf := slotReqOf
  copyPropCert3 fns fn fn' slice out0 liveIn cmap pm0 :=
    let c := computeCopyPropCert fns fn fn' slice out0 liveIn cmap pm0
    (c.reach, c.pConst, c.pEq)
  checkFnSlotAlloc := checkFnSlotAlloc

def computePcWeights (entry : Nat) (slice : Array Instr) : Array Nat :=
  computePcWeightsGen rb64SlotHeuristicOps entry slice

def buildWebs (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : WebInfo :=
  buildWebsGen rb64SlotHeuristicOps fns fn slice liveIn

def buildGraph (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (wi : WebInfo) (pcWeights : Array Nat) : GraphData :=
  buildGraphGen rb64SlotHeuristicOps fns fn slice liveIn wi pcWeights

def virtReads (fns : Array FnInfo) (fn : FnInfo) (ins : Instr) (fk : FoldKind) (u : Nat) : Bool :=
  virtReadsGen rb64SlotHeuristicOps fns fn ins fk u

def adjustFuseRootSp (slice : Array Instr) (isJumpTgt : Array Bool)
    (vcSparse : Array (Array (Nat × UInt64))) (sd0 : Nat) (imm : UInt64) (m : Nat) : Nat :=
  adjustFuseRootSpGen rb64SlotHeuristicOps slice isJumpTgt vcSparse sd0 imm m

def analyzeVirtCopyProp (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (pcWeights : Array Nat) (allowSinking : Bool) : VirtPlan :=
  analyzeVirtCopyPropGen rb64SlotHeuristicOps fns fn slice liveIn pcWeights allowSinking

def computeUnitConsts (fns : Array FnInfo) (slice : Array Instr) (wi : WebInfo) (gd : GraphData)
    (cr : CoalResult) (units : Array ColorUnit) (vp : VirtPlan) : Array (Option UInt64) :=
  computeUnitConstsGen rb64SlotHeuristicOps fns slice wi gd cr units vp

def allocFnWithPlan (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (wi : WebInfo) (gd : GraphData)
    (vp? : Option VirtPlan) (pcWeights : Array Nat)
    (useCopyProp useConstPool allowSinking preferHintsFirst : Bool)
    (allowMulti allowFixedSlice : Bool) (kLim : Nat) : Option AllocOut :=
  allocFnWithPlanGen rb64SlotHeuristicOps fns fn slice liveIn wi gd vp? pcWeights
    useCopyProp useConstPool allowSinking preferHintsFirst allowMulti allowFixedSlice kLim

def allocFn (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Option AllocOut :=
  allocFnGen rb64SlotHeuristicOps fns fn slice liveIn

/-! ## 3. Whole-Program Validated Pass (`slotAlloc` & Certified Parallel `slotAllocPar`) -/

/-- Identity fallback candidate for a single function `fn` (preserves slots and code verbatim). -/
@[expose] public def identityAlloc (fn : FnInfo) (slice : Array Instr) : AllocOut :=
  let idRow := (Array.range fn.numSlots.toNat).map UInt16.ofNat
  ⟨fn.numSlots, Array.replicate slice.size idRow, slice, Array.range slice.size⟩

/-- Select and validate the per-function slot allocation candidate (falling back to
`identityAlloc` if the heuristic fails validation). -/
@[expose] public def chooseSlotFn (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Option (AllocOut × Bool) :=
  let fallback (_ : Unit) : Option (AllocOut × Bool) :=
    let idOut := identityAlloc fn slice
    if checkFnSlotAlloc fns fn idOut.newNumSlots slice liveIn idOut.cmap idOut.pre idOut.pcMap then
      some (idOut, false)
    else none
  match allocFn fns fn slice liveIn with
  | some out =>
    if checkFnSlotAlloc fns fn out.newNumSlots slice liveIn out.cmap out.pre out.pcMap then
      let chg := out.pre.size < slice.size || out.newNumSlots < fn.numSlots || out.pre != slice
      some (out, chg)
    else fallback ()
  | none => fallback ()

/-- Validate and select per-function slot allocation with per-function fail-safe fallback. -/
@[expose] public def buildAllSlotFns (P : Prog) (i : Nat) (acc : Array FnSliceBuild) (tot : Nat)
    (anyChanged : Bool) : Option (Array FnSliceBuild × Nat) :=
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

/-- Post-compile verified native RB64 bytecode liveness slot-coloring & copy/constant
propagation pass. Returns `P` unchanged if `P` is not well-formed/closed, validation fails,
or no function improves. -/
@[expose] public def slotAlloc (P : Prog) : Prog :=
  if !P.wf || !P.closed || P.fns.size == 0 then P
  else
    match buildAllSlotFns P 0 #[] 0 false with
    | none => P
    | some (builds, _) =>
      Prog.copyStackMeta P (emitAllSlices P.fnNames builds 0 0 #[] #[] P.callTables)

/-! ### Certified LPT-Parallel Wrapper (`slotAllocPar`) -/

def lptAssignRB64 (costs : Array Nat) (numBuckets : Nat) : Array (Array Nat) := Id.run do
  let k := max 1 numBuckets
  let n := costs.size
  let idxs := (Array.range n).qsort fun i j =>
    let ci := costs.getD i 0
    let cj := costs.getD j 0
    if ci != cj then ci > cj else i < j
  let mut bCosts := Array.replicate k 0
  let mut buckets : Array (Array Nat) := Array.replicate k #[]
  for idx in idxs do
    let mut best := 0
    let mut bestC := bCosts.getD 0 0
    for b in [1:k] do
      let c := bCosts.getD b 0
      if c < bestC then
        best := b
        bestC := c
    buckets := buckets.modify best (·.push idx)
    bCosts := bCosts.setIfInBounds best (bestC + costs.getD idx 0)
  return buckets

/-- Input work item for `parEvalFinLptRB64` carrying `item = mkItem idx`. -/
structure ParFinInRB64 {δ : Type} (n : Nat) (mkItem : Fin n → δ) where
  idx : Fin n
  item : δ
  hItem : item = mkItem idx

/-- Output work item for `parEvalFinLptRB64` carrying `val = g idx`. -/
structure ParFinDoneRB64 {α : Type} (n : Nat) (g : Fin n → α) where
  idx : Fin n
  val : α
  hVal : val = g idx

/-- Certified LPT-balanced `Task.spawn` array evaluator returning
`{ arr // arr = Array.ofFn g }`. -/
@[expose] public def parEvalFinLptRB64 {α δ : Type} (workers threshold : Nat)
    (costs : Array Nat) (n : Nat) (g : Fin n → α) (mkItem : Fin n → δ)
    (mkWorker : Unit → { f : δ → α // ∀ i : Fin n, f (mkItem i) = g i }) :
    { arr : Array α // arr = Array.ofFn g } :=
  if workers ≤ 1 || n < threshold then
    ⟨Array.ofFn g, rfl⟩
  else
    let buckets := lptAssignRB64 costs workers
    let tasks := buckets.map fun (rawB : Array Nat) =>
      let b : Array (ParFinInRB64 n mkItem) := rawB.filterMap fun i =>
        if h : i < n then
          let fi : Fin n := ⟨i, h⟩
          some ⟨fi, mkItem fi, rfl⟩
        else none
      Task.spawn fun () =>
        let wf := mkWorker ()
        b.map fun (p : ParFinInRB64 n mkItem) =>
          (⟨p.1, wf.1 p.2, by rw [p.3, wf.2 p.1]⟩ : ParFinDoneRB64 n g)
    let slots := Id.run do
      let mut out : Array (Option (ParFinDoneRB64 n g)) := Array.replicate n none
      for t in tasks do
        for d in t.get do
          out := out.setIfInBounds d.idx.1 (some d)
      return out
    let arr : Array α := Array.ofFn fun i : Fin n =>
      match slots[i.1]? with
      | some (some d) => if d.idx = i then d.val else g i
      | _ => g i
    have hEq : arr = Array.ofFn g := by
      dsimp only [arr]
      congr 1
      funext i
      split
      · next d _ =>
        split
        · next hIdx => rw [d.hVal, hIdx]
        · rfl
      · rfl
    ⟨arr, hEq⟩

/-- Clone `FnInfo` scalars to avoid cross-core atomic refcount contention. -/
@[expose] public def cloneFnInfo (fn : FnInfo) : FnInfo :=
  ⟨UInt32.ofNat fn.entry.toNat, UInt32.ofNat fn.codeLen.toNat,
   UInt16.ofNat fn.arity.toNat, UInt16.ofNat fn.retCount.toNat,
   UInt16.ofNat fn.numSlots.toNat⟩

theorem cloneFnInfo_eq (fn : FnInfo) : cloneFnInfo fn = fn := by
  cases fn; simp [cloneFnInfo]

theorem map_cloneFnInfo_eq (fns : Array FnInfo) : fns.map cloneFnInfo = fns := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp [cloneFnInfo_eq]

/-- Per-function worker item for `slotAllocPar`. -/
structure ParFnItemRB64 where
  fn : FnInfo
  slice : Array Instr

/-- Per-function liveness + slot allocation worker step. -/
@[expose] public def slotFnStep (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    Option (FnSliceBuild × Bool) :=
  let liveIn := computeLiveHints fns fn slice
  if !(checkFnLive fns fn slice liveIn) then
    none
  else
    match chooseSlotFn fns fn slice liveIn with
    | none => none
    | some (out, chg) => some (⟨fn, out.newNumSlots, out.pre, out.pcMap⟩, chg)

/-- Isolated per-worker function cloning `fns` once per task. -/
@[expose] public def slotAllocWorker (fns : Array FnInfo) (slices : Array (Array Instr))
    (hSlices : slices.size = fns.size) (_ : Unit) :
    { f : ParFnItemRB64 → Option (FnSliceBuild × Bool) //
      ∀ i : Fin fns.size,
        f ⟨cloneFnInfo fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩ =
          slotFnStep fns fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)) } :=
  let fnsL := fns.map cloneFnInfo
  have hFns : fnsL = fns := map_cloneFnInfo_eq fns
  ⟨fun it => slotFnStep fnsL (cloneFnInfo it.fn) it.slice,
   fun i => by simp [hFns, cloneFnInfo_eq]⟩

/-- Fold pre-evaluated parallel per-function slot builds into `(builds, tot)`. -/
@[expose] public def foldSlotBuilds (P : Prog) (res : Array (Option (FnSliceBuild × Bool)))
    (hRes : res.size = P.fns.size) :
    (i : Nat) → Array FnSliceBuild → Nat → Bool → Option (Array FnSliceBuild × Nat)
  | i, builds, tot, anyChg =>
    if h : i < P.fns.size then
      match res[i]'(Nat.lt_of_lt_of_eq h hRes.symm) with
      | none => none
      | some (b, chg) =>
        foldSlotBuilds P res hRes (i + 1) (builds.push b) (tot + b.pre.size) (anyChg || chg)
    else if anyChg && tot < 2 ^ 32 then some (builds, tot) else none
  termination_by i => P.fns.size - i
  decreasing_by omega

/-- Parallel native RB64 `slotAlloc`: LPT-balances per-function liveness hinting, validation,
and slot allocation across `workers` tasks, then emits sequentially via `emitAllSlices`. -/
@[expose] public def slotAllocPar (P : Prog) (workers : Nat := 24) (threshold : Nat := 16) : Prog :=
  if !P.wf || !P.closed || P.fns.size == 0 then P
  else if workers ≤ 1 || P.fns.size < threshold then slotAlloc P
  else
    let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
    let slices := P.fns.map (extractSlice P.code)
    have hSlices : slices.size = P.fns.size := Array.size_map
    let g : Fin P.fns.size → Option (FnSliceBuild × Bool) := fun i =>
      slotFnStep P.fns P.fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm))
    let mkItem : Fin P.fns.size → ParFnItemRB64 := fun i =>
      ⟨cloneFnInfo P.fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩
    let res := parEvalFinLptRB64 workers threshold costs P.fns.size g mkItem
      (slotAllocWorker P.fns slices hSlices)
    have hSz : res.1.size = P.fns.size := by
      rw [res.2, Array.size_ofFn]
    match foldSlotBuilds P res.1 hSz 0 (Array.mkEmpty P.fns.size) 0 false with
    | none => P
    | some (builds, _) =>
      Prog.copyStackMeta P (emitAllSlices P.fnNames builds 0 0 #[] #[] P.callTables)

end LeanQbe.T.FastInterp.RB64
