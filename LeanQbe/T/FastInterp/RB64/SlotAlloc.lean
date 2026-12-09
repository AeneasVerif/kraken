/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.SlotAllocCopyProp

/-!
# Native RB64 Verified Slot Allocation & Copy/Const Propagation (`RB64.SlotAlloc`)

M1-clean (`0` proof imports, `0` `FastInterp.Instr`/`CallBank` imports) native port of bytecode
liveness slot-coloring, copy coalescing, constant propagation, and `movi` sinking onto `RB64.Prog`:
* Trusted local Boolean validator (`checkFnSlotAlloc`, `@[expose]`) verifying entry-arg identity,
  slot bounds, `Instr.wf`, target bounds, and `checkSlotInst` (`checkFnCopyProp`).
* Untrusted per-function heuristics (`computePcWeights`, `buildWebs`, `buildGraph`,
  `coalesceWebsWith`, `buildColorUnits`, `colorUnitsWith`, `analyzeVirtCopyProp`, `allocFn`)
  kept non-`@[expose]` in `public section` so public `.olean` stays `< 2.0 MB` (`A8`) while
  matching `FastInterp.slotAllocPar (R.toFI)` bit-for-bit across all 9/9 corpus modules.
* Validated whole-program sequential (`slotAlloc`) and certified LPT-parallel (`slotAllocPar`)
  drivers emitting through the shared `emitAllSlices` builder from `RB64.Live`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-! ## 1. Trusted Boolean Validator (`checkFnSlotAlloc`) -/

/-- Candidate per-function slot-allocation result (before validation). -/
structure AllocOut where
  newNumSlots : UInt16
  cmap : Array (Array Slot)
  pre : Array Instr
  pcMap : Array Nat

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

/-! ## 2. Untrusted Heuristic Helpers (Non-`@[expose]` for Compact Public `.olean`) -/

/-- Extract `resBase` if `ins` is `.core (.bret resBase)`. -/
private def isRet? : Instr → Option Slot
  | .core (.bret resBase) => some resBase
  | _ => none

/-- Check whether `ins` lowers to `FastInterp.Instr.addM` (`add` or `addzw`). -/
private def isAddMOp : Instr → Bool
  | .core (.add ..) | .core (.addzw ..) => true
  | _ => false

/-- Check whether `ins` lowers to `ld4` or `st4` (zero-displacement 32-bit load/store). -/
private def isLd4OrSt4 : Instr → Bool
  | .core (.lwu _ _ disp) | .core (.sw _ _ disp) => disp == 0
  | _ => false

/-- Check whether `ins` lowers to `ld1` or `st1` (zero-displacement 8-bit load/store). -/
private def isLd1OrSt1 : Instr → Bool
  | .core (.lbu _ _ disp) | .core (.sb _ _ disp) => disp == 0
  | _ => false

/-- Check whether `ins` is an un-targeted `Fuse` address-mode setup op
(`addI`/`shlI`/`addM`/`andI`). -/
private def isFuseSetupOp : Instr → Bool
  | .core (.addi ..) | .core (.addizw ..) | .core (.slli ..) | .core (.sllizw ..)
  | .core (.add ..) | .core (.addzw ..) | .core (.andi ..) => true
  | _ => false

/-- Check whether `ins` is a `Fuse` root op (`st{1,4,8}`/`ld{1,4,8}`/`jnz`). -/
private def isFuseRootOp : Instr → Bool
  | .core (.sw _ _ disp) | .core (.sb _ _ disp) | .core (.sd _ _ disp)
  | .core (.lwu _ _ disp) | .core (.lbu _ _ disp) | .core (.ld _ _ disp) => disp == 0
  | .core (.bnez ..) => true
  | _ => false

/-- Estimate dynamic execution weight per local PC (`10 ^ min depth 6`) from backward jump
edges (collapsing multiple back-edges to the same loop header via `maxBack`). -/
def computePcWeights (entry : Nat) (slice : Array Instr) : Array Nat :=
  let n := slice.size
  let maxBack := Id.run do
    let mut mb := Array.replicate n 0
    for k in [:n] do
      match instrTgt? (slice.getD k .trap) with
      | some tgt =>
        if entry ≤ tgt.toNat then
          let t := tgt.toNat - entry
          if t ≤ k && t < n then
            let cur := mb.getD t 0
            if k + 1 > cur then mb := mb.setIfInBounds t (k + 1)
      | none => pure ()
    return mb
  let (dAdd, dSub) := Id.run do
    let mut a := Array.replicate (n + 1) 0
    let mut s := Array.replicate (n + 1) 0
    for t in [:n] do
      let e := maxBack.getD t 0
      if e > t && e ≤ n then
        a := a.setIfInBounds t (a.getD t 0 + 1)
        s := s.setIfInBounds e (s.getD e 0 + 1)
    return (a, s)
  Id.run do
    let mut out := Array.replicate n 1
    let mut depth := 0
    for k in [:n] do
      depth := depth + dAdd.getD k 0 - dSub.getD k 0
      let d := min depth 6
      out := out.setIfInBounds k (10 ^ d)
    return out

/-- Total fuel-bounded Union-Find root lookup (read-only). -/
def ufFindFuel : Nat → Array Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, par, x =>
    let p := par.getD x x
    if p == x then x else ufFindFuel fuel par p

/-- Total Union-Find root lookup with fuel bounded by `par.size`. -/
def ufFind (par : Array Nat) (x : Nat) : Nat :=
  ufFindFuel par.size par x

/-- Union-by-size on `(par, sz)`. -/
def ufUnion (par sz : Array Nat) (a b : Nat) : Array Nat × Array Nat :=
  let ra := ufFind par a
  let rb := ufFind par b
  if ra == rb then (par, sz)
  else
    let sa := sz.getD ra 1
    let sb := sz.getD rb 1
    if sa < sb then
      (par.setIfInBounds ra rb, sz.setIfInBounds rb (sa + sb))
    else
      (par.setIfInBounds rb ra, sz.setIfInBounds ra (sa + sb))

/-- Check symmetric adjacency in `O(min(deg u, deg v))`. -/
def hasEdge (adj : Array (Array Nat)) (u v : Nat) : Bool :=
  let au := adj.getD u #[]
  let av := adj.getD v #[]
  if au.size ≤ av.size then au.contains v else av.contains u

/-- Add an undirected interference edge `(u, v)` (`u ≠ v`) if absent. -/
def addEdge (adj : Array (Array Nat)) (u v : Nat) : Array (Array Nat) :=
  if u == v || hasEdge adj u v then adj
  else
    let adj1 := adj.modify u (·.push v)
    adj1.modify v (·.push u)

/-- Push `v` onto `arr[u]` in-place when `u < arr.size`. -/
def pushAt {α : Type} (arr : Array (Array α)) (u : Nat) (v : α) : Array (Array α) :=
  arr.modify u (·.push v)

/-- Live-range web decomposition of `(slice, liveIn)`. -/
structure WebInfo where
  liveVars : Array (Array Nat)
  webAt : Array (Array Nat)
  numWebs : Nat

/-- Partition live `(k, v)` pairs into connected live-range webs (`webAt[k][v] = 1 + w`, `0` =
dead). -/
def buildWebs (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : WebInfo :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let entry := fn.entry.toNat
  let (liveVars, nodeAt, numNodes) := Id.run do
    let mut lvs : Array (Array Nat) := Array.mkEmpty n
    let mut nAt : Array (Array Nat) := Array.mkEmpty n
    let mut nextId := 0
    for k in [:n] do
      let lrow := liveIn.getD k #[]
      let mut lv : Array Nat := #[]
      let mut nrow := Array.replicate ns 0
      for v in [:ns] do
        if lrow.getD v false then
          lv := lv.push v
          nrow := nrow.setIfInBounds v (nextId + 1)
          nextId := nextId + 1
      lvs := lvs.push lv
      nAt := nAt.push nrow
    return (lvs, nAt, nextId)
  let par := Id.run do
    let mut p := Array.range numNodes
    let mut sz := Array.replicate numNodes 1
    for k in [:n] do
      let ins := slice.getD k .trap
      let rowK := nodeAt.getD k #[]
      let incSlot? : Option Nat := (isIncjlt? ins).map (·.toNat)
      for s in instrSuccs entry n k ins do
        if s < n then
          let rowS := nodeAt.getD s #[]
          for v in liveVars.getD s #[] do
            if !(isDefSlot fns ins v) || incSlot? == some v then
              let n1 := rowK.getD v 0
              let n2 := rowS.getD v 0
              if n1 > 0 && n2 > 0 then
                let (p', sz') := ufUnion p sz (n1 - 1) (n2 - 1)
                p := p'
                sz := sz'
    return p
  let (rootToWeb, numWebs) := Id.run do
    let mut r2w := Array.replicate numNodes 0
    let mut cnt := 0
    for i in [:numNodes] do
      let r := ufFind par i
      if r2w.getD r 0 == 0 then
        r2w := r2w.setIfInBounds r (cnt + 1)
        cnt := cnt + 1
    return (r2w, cnt)
  let webAt := Id.run do
    let mut wAt : Array (Array Nat) := Array.mkEmpty n
    for k in [:n] do
      let rowK := nodeAt.getD k #[]
      let mut wrow := Array.replicate ns 0
      for v in liveVars.getD k #[] do
        let nid := rowK.getD v 0
        if nid > 0 then
          let r := ufFind par (nid - 1)
          wrow := wrow.setIfInBounds v (rootToWeb.getD r 0)
      wAt := wAt.push wrow
    return wAt
  ⟨liveVars, webAt, numWebs⟩

/-- Candidate copy instruction for coalescing. -/
structure CopyCand where
  weight : Nat
  isZext : Bool
  deadSrc : Bool
  wd : Nat
  wa : Nat

/-- Collected multi-slot slices, dummy return webs, and base interferences for one function. -/
structure GraphData where
  numWebs : Nat
  preColor : Array (Option Nat)
  webWeight : Array Nat
  adj : Array (Array Nat)
  prefHints : Array (Nat × Nat)
  copies : Array CopyCand
  slices : Array (Array Nat)
  inMultiSlice : Array Bool
  retSliceBaseWeb : Array (Option Nat)
  webMaxPcW : Array Nat := #[]

/-- Construct the web interference graph, loop-weighted priorities, multi-slot slices, copy
candidates, and `Fuse` soft anti-hints. -/
def buildGraph (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (wi : WebInfo) (pcWeights : Array Nat) : GraphData :=
  let n := slice.size
  let entry := fn.entry.toNat
  let (numWebs, slices, retBaseW, extraEdges) := Id.run do
    let mut nw := wi.numWebs
    let mut sls : Array (Array Nat) := #[]
    let mut rbw : Array (Option Nat) := Array.replicate n none
    let mut ex : Array (Nat × Nat) := #[]
    for k in [:n] do
      let ins := slice.getD k .trap
      let wrowK := wi.webAt.getD k #[]
      match instrCallInfo? ins with
      | some (fnIdx, argBase, retBase) =>
        match fns[fnIdx.toNat]? with
        | none => pure ()
        | some callee =>
          let ar := callee.arity.toNat
          if ar ≥ 2 then
            let mut arr := Array.mkEmpty ar
            let mut ok := true
            for i in [:ar] do
              let w1 := wrowK.getD (argBase.toNat + i) 0
              if w1 > 0 then arr := arr.push (w1 - 1) else ok := false
            if ok then sls := sls.push arr
          let rc := callee.retCount.toNat
          if rc ≥ 2 && k + 1 < n then
            let wrowN := wi.webAt.getD (k + 1) #[]
            let lvN := wi.liveVars.getD (k + 1) #[]
            let mut arr := Array.mkEmpty rc
            for i in [:rc] do
              let w1 := wrowN.getD (retBase.toNat + i) 0
              if w1 > 0 then
                arr := arr.push (w1 - 1)
              else
                let dw := nw
                nw := nw + 1
                arr := arr.push dw
                for v in lvN do
                  if !(inRange retBase.toNat rc v) then
                    let wv1 := wrowN.getD v 0
                    if wv1 > 0 then ex := ex.push (dw, wv1 - 1)
            sls := sls.push arr
            rbw := rbw.setIfInBounds k (arr[0]?)
      | none =>
        if let some resBase := isRet? ins then
          let rc := fn.retCount.toNat
          if rc ≥ 2 then
            let mut arr := Array.mkEmpty rc
            let mut ok := true
            for i in [:rc] do
              let w1 := wrowK.getD (resBase.toNat + i) 0
              if w1 > 0 then arr := arr.push (w1 - 1) else ok := false
            if ok then sls := sls.push arr
    return (nw, sls, rbw, ex)
  let inMultiSlice := Id.run do
    let mut ms := Array.replicate numWebs false
    for sl in slices do
      for w in sl do
        ms := ms.setIfInBounds w true
    return ms
  let preColor := Id.run do
    let mut pc : Array (Option Nat) := Array.replicate numWebs none
    let wrow0 := wi.webAt.getD 0 #[]
    for v in wi.liveVars.getD 0 #[] do
      if v < fn.arity.toNat then
        let w1 := wrow0.getD v 0
        if w1 > 0 then pc := pc.setIfInBounds (w1 - 1) (some v)
    return pc
  let (webWeight, webMaxPcW) := Id.run do
    let mut wt := Array.replicate numWebs 0
    let mut mpw := Array.replicate numWebs 0
    let bump (wt0 mpw0 : Array Nat) (w1 w : Nat) : Array Nat × Array Nat :=
      if w1 > 0 then
        let idx := w1 - 1
        (wt0.setIfInBounds idx (wt0.getD idx 0 + w),
          mpw0.setIfInBounds idx (max (mpw0.getD idx 0) w))
      else (wt0, mpw0)
    for k in [:n] do
      let ins := slice.getD k .trap
      let w := pcWeights.getD k 1
      let wrowK := wi.webAt.getD k #[]
      for u in instrUses fns fn ins do
        let (wt', mpw') := bump wt mpw (wrowK.getD u 0) w
        wt := wt'; mpw := mpw'
      if k + 1 < n then
        let wrowN := wi.webAt.getD (k + 1) #[]
        match instrDef0? ins with
        | some d0 =>
          let (wt', mpw') := bump wt mpw (wrowN.getD d0.toNat 0) w
          wt := wt'; mpw := mpw'
        | none => pure ()
        match instrDef1? ins with
        | some d1 =>
          let (wt', mpw') := bump wt mpw (wrowN.getD d1.toNat 0) w
          wt := wt'; mpw := mpw'
        | none => pure ()
        if let some (fnIdx, _, retBase) := instrCallInfo? ins then
          if let some callee := fns[fnIdx.toNat]? then
            for i in [:callee.retCount.toNat] do
              let (wt', mpw') := bump wt mpw (wrowN.getD (retBase.toNat + i) 0) w
              wt := wt'; mpw := mpw'
    return (wt, mpw)
  let (adj, prefHints, copies) := Id.run do
    let mut g : Array (Array Nat) := Array.replicate numWebs #[]
    let mut ph : Array (Nat × Nat) := #[]
    let mut cps : Array CopyCand := #[]
    for (u, v) in extraEdges do
      g := addEdge g u v
    for sl in slices do
      for i in [:sl.size] do
        for j in [i + 1 : sl.size] do
          g := addEdge g (sl.getD i 0) (sl.getD j 0)
    let lv0 := wi.liveVars.getD 0 #[]
    let wrow0 := wi.webAt.getD 0 #[]
    for i in [:lv0.size] do
      let v1 := lv0.getD i 0
      if v1 < fn.arity.toNat then
        let w1 := wrow0.getD v1 0
        for j in [i + 1 : lv0.size] do
          let v2 := lv0.getD j 0
          if v2 < fn.arity.toNat then
            let w2 := wrow0.getD v2 0
            if w1 > 0 && w2 > 0 then g := addEdge g (w1 - 1) (w2 - 1)
    for k in [:n] do
      let ins := slice.getD k .trap
      let wrowK := wi.webAt.getD k #[]
      match isCopyInstr ins with
      | some (d, a) =>
        if k + 1 < n then
          let wrowN := wi.webAt.getD (k + 1) #[]
          let wd1 := wrowN.getD d.toNat 0
          let wa1 := wrowK.getD a.toNat 0
          if wd1 > 0 && wa1 > 0 then
            let deadS := !((liveIn.getD (k + 1) #[]).getD a.toNat false)
            cps := cps.push ⟨pcWeights.getD k 1, false, deadS, wd1 - 1, wa1 - 1⟩
            for v in wi.liveVars.getD (k + 1) #[] do
              if v != d.toNat && v != a.toNat then
                let wv1 := wrowN.getD v 0
                if wv1 > 0 then g := addEdge g (wd1 - 1) (wv1 - 1)
      | none =>
        match ins with
        | .fbr (.incjlt i lim _) =>
          let wi1 := wrowK.getD i.toNat 0
          let wl1 := wrowK.getD lim.toNat 0
          if i != lim && wi1 > 0 && wl1 > 0 then
            g := addEdge g (wi1 - 1) (wl1 - 1)
          if wi1 > 0 then
            for s in instrSuccs entry n k ins do
              if s < n then
                let wrowS := wi.webAt.getD s #[]
                for v in wi.liveVars.getD s #[] do
                  if v != i.toNat then
                    let wv1 := wrowS.getD v 0
                    if wv1 > 0 then g := addEdge g (wi1 - 1) (wv1 - 1)
        | .core (.bcall fnIdx _ retBase) =>
          if k + 1 < n then
            if let some callee := fns[fnIdx.toNat]? then
              let rc := callee.retCount.toNat
              let wrowN := wi.webAt.getD (k + 1) #[]
              let lvN := wi.liveVars.getD (k + 1) #[]
              for i in [:rc] do
                let wd1 := wrowN.getD (retBase.toNat + i) 0
                if wd1 > 0 then
                  for v in lvN do
                    if !(inRange retBase.toNat rc v) then
                      let wv1 := wrowN.getD v 0
                      if wv1 > 0 then g := addEdge g (wd1 - 1) (wv1 - 1)
        | _ =>
          if k + 1 < n then
            let wrowN := wi.webAt.getD (k + 1) #[]
            let lvN := wi.liveVars.getD (k + 1) #[]
            match instrDef1? ins, instrDef0? ins with
            | some d1, some d0 =>
              let w0 := wrowN.getD d0.toNat 0
              let w1 := wrowN.getD d1.toNat 0
              if d0 != d1 && w0 > 0 && w1 > 0 then
                g := addEdge g (w0 - 1) (w1 - 1)
              for wd1 in [w0, w1] do
                if wd1 > 0 then
                  for v in lvN do
                    if v != d0.toNat && v != d1.toNat then
                      let wv1 := wrowN.getD v 0
                      if wv1 > 0 then g := addEdge g (wd1 - 1) (wv1 - 1)
            | none, some d0 =>
              let wd1 := wrowN.getD d0.toNat 0
              if wd1 > 0 then
                for v in lvN do
                  if v != d0.toNat then
                    let wv1 := wrowN.getD v 0
                    if wv1 > 0 then g := addEdge g (wd1 - 1) (wv1 - 1)
            | _, _ => pure ()
            match ins with
            | .core (.addi u i imm) =>
              let wu1 := wrowN.getD u.toNat 0
              let wi1 := wrowK.getD i.toNat 0
              let nextIsCmp := match slice.getD (k + 1) .trap with
                | .opt (.cmp ..) => imm == 1
                | _ => false
              if nextIsCmp then
                if wu1 > 0 && wi1 > 0 && wu1 != wi1 then
                  ph := ph.push (wu1 - 1, wi1 - 1)
              else
                let (k1, uSrc) := match isCopyInstr (slice.getD (k + 1) .trap) with
                  | some (u', a') =>
                    if a' == u && k + 2 < n then (k + 2, u') else (k + 1, u)
                  | none => (k + 1, u)
                let ins1 := slice.getD k1 .trap
                match ins1 with
                | .core (.slli t u' 2) =>
                  if u' == uSrc && k1 + 2 < n then
                    if isAddMOp (slice.getD (k1 + 1) .trap) &&
                        isLd4OrSt4 (slice.getD (k1 + 2) .trap) then
                      if wu1 > 0 && wi1 > 0 then g := addEdge g (wu1 - 1) (wi1 - 1)
                      let wt1 := (wi.webAt.getD (k1 + 1) #[]).getD t.toNat 0
                      if wt1 > 0 && wi1 > 0 then g := addEdge g (wt1 - 1) (wi1 - 1)
                | _ =>
                  if isAddMOp ins1 && isLd1OrSt1 (slice.getD (k1 + 1) .trap) &&
                      wu1 > 0 && wi1 > 0 then
                    g := addEdge g (wu1 - 1) (wi1 - 1)
            | .core (.slli t i 2) =>
              if k + 2 < n then
                if isAddMOp (slice.getD (k + 1) .trap) &&
                    isLd4OrSt4 (slice.getD (k + 2) .trap) then
                  let wt1 := wrowN.getD t.toNat 0
                  let wi1 := wrowK.getD i.toNat 0
                  if wt1 > 0 && wi1 > 0 then g := addEdge g (wt1 - 1) (wi1 - 1)
            | _ => pure ()
    return (g, ph, cps)
  ⟨numWebs, preColor, webWeight, adj, prefHints, copies, slices, inMultiSlice, retBaseW, webMaxPcW⟩

/-- Result of copy coalescing over webs. -/
structure CoalResult where
  par : Array Nat
  preColor : Array (Option Nat)
  weight : Array Nat
  adj : Array (Array Nat)
  hints : Array (Array Nat)
  incHints : Array (Array Nat) := #[]
  hintWeights : Array (Array (Nat × Nat)) := #[]
  maxPcW : Array Nat := #[]

/-- Conservative Briggs pressure guard against virtual slot limit `kLim`. -/
def briggsOk (adj : Array (Array Nat)) (par : Array Nat) (u v : Nat)
    (kLim : Nat := 256) : Bool :=
  let au := adj.getD u #[]
  let av := adj.getD v #[]
  if au.size + av.size < kLim then true
  else
    Id.run do
      let mut hi := 0
      for nb in au do
        let r := ufFind par nb
        if r != u && r != v && (adj.getD r #[]).size ≥ kLim then
          hi := hi + 1
      for nb in av do
        let r := ufFind par nb
        if r != u && r != v && !(hasEdge adj u r) && (adj.getD r #[]).size ≥ kLim then
          hi := hi + 1
      return hi < kLim

/-- Fuel-bounded offset Union-Find lookup returning `(root, offset)`. -/
def findSliceOffFuel : Nat → Array Nat → Array Int → Nat → Int → Nat × Int
  | 0, _, _, cur, acc => (cur, acc)
  | f + 1, par, off, cur, acc =>
    let p := par.getD cur cur
    if p == cur then (cur, acc)
    else findSliceOffFuel f par off p (acc + off.getD cur 0)

/-- Build initial per-web slice group map, relative offset, member lists, and propagated fixed
colors from `gd.slices` and `gd.preColor`. -/
def initSliceGroups (gd : GraphData) :
    Array Nat × Array Int × Array (Array (Nat × Int)) × Array (Option Nat) := Id.run do
  let mut sp := Array.range gd.numWebs
  let mut so : Array Int := Array.replicate gd.numWebs 0
  for sl in gd.slices do
    if sl.size ≥ 2 then
      let w0 := sl.getD 0 0
      for i in [1 : sl.size] do
        let wi := sl.getD i 0
        let (r0, o0) := findSliceOffFuel sp.size sp so w0 0
        let (ri, oi) := findSliceOffFuel sp.size sp so wi 0
        let delta : Int := o0 + (i : Int) - oi
        if r0 != ri then
          sp := sp.setIfInBounds ri r0
          so := so.setIfInBounds ri delta
  let mut wg := Array.replicate gd.numWebs 0
  let mut wo : Array Int := Array.replicate gd.numWebs 0
  let mut mems : Array (Array (Nat × Int)) := Array.replicate gd.numWebs #[]
  for w in [:gd.numWebs] do
    let (r, o) := findSliceOffFuel sp.size sp so w 0
    wg := wg.setIfInBounds w r
    wo := wo.setIfInBounds w o
    mems := mems.modify r (·.push (w, o))
  let mut fixedC := gd.preColor
  for gr in [:gd.numWebs] do
    let ms := mems.getD gr #[]
    if ms.size > 1 then
      let mut minO : Int := (ms.getD 0 (0, 0)).2
      for (_, o) in ms do if o < minO then minO := o
      let mut fb : Option Nat := none
      for (w, o) in ms do
        if let some pc := gd.preColor.getD w none then
          let rel := o - minO
          if (pc : Int) ≥ rel then fb := some ((pc : Int) - rel).toNat
      if let some b := fb then
        for (w, o) in ms do
          fixedC := fixedC.setIfInBounds w (some (b + (o - minO).toNat))
  return (wg, wo, mems, fixedC)

/-- Plan a slice-consistent coalescing step between `ru` and `rv`, returning `some newFixed`
assignments on success or `none` if unsafe. -/
def planSliceCoalesce (p : Array Nat) (g : Array (Array Nat))
    (fixedC : Array (Option Nat)) (mu mv : Array (Nat × Int))
    (ru rv gu gv : Nat) (ou ov : Int) : Option (Array (Nat × Nat)) :=
  if gu == gv then
    match fixedC.getD ru none, fixedC.getD rv none with
    | some c1, some c2 => if c1 == c2 then some #[] else none
    | some c1, none =>
      if (g.getD rv #[]).all (fun nb => fixedC.getD (ufFind p nb) none != some c1) then
        some #[(ru, c1), (rv, c1)]
      else none
    | none, some c2 =>
      if (g.getD ru #[]).all (fun nb => fixedC.getD (ufFind p nb) none != some c2) then
        some #[(ru, c2), (rv, c2)]
      else none
    | none, none => some #[]
  else Id.run do
    let delta : Int := ou - ov
    let mut minO : Int := 0
    let mut first := true
    for (_, o) in mu do if first || o < minO then minO := o; first := false
    for (_, o) in mv do
      let o' := o + delta
      if first || o' < minO then minO := o'; first := false
    let checkMems := fun (arr : Array (Nat × Int)) (sh : Int) (fb0 : Option Nat) => Id.run do
      let mut fb1 := fb0
      let mut good := true
      for (w, o) in arr do
        let rw := ufFind p w
        if let some fc := fixedC.getD rw none then
          let rel := (o + sh) - minO
          if (fc : Int) < rel then good := false
          else
            let b := ((fc : Int) - rel).toNat
            match fb1 with
            | none => fb1 := some b
            | some b0 => if b0 != b then good := false
      return (fb1, good)
    let (fb1, ok1) := checkMems mu 0 none
    if !ok1 then return none
    let (fb2, ok2) := checkMems mv delta fb1
    if !ok2 then return none
    for (w1, o1) in mu do
      let r1 := ufFind p w1
      for (w2, o2) in mv do
        if o1 == o2 + delta then
          let r2 := ufFind p w2
          if r1 != r2 && hasEdge g r1 r2 then return none
    let mut newFixed : Array (Nat × Nat) := #[]
    if let some b := fb2 then
      let checkFixed := fun (arr : Array (Nat × Int)) (sh : Int) => Id.run do
        let mut acc : Array (Nat × Nat) := #[]
        for (w, o) in arr do
          let rw := ufFind p w
          let cVal := b + ((o + sh) - minO).toNat
          acc := acc.push (rw, cVal)
          for nb in g.getD rw #[] do
            if fixedC.getD (ufFind p nb) none == some cVal then
              return (false, #[])
        return (true, acc)
      let (om1, fx1) := checkFixed mu 0
      if !om1 then return none
      let (om2, fx2) := checkFixed mv delta
      if !om2 then return none
      newFixed := fx1 ++ fx2
    return some newFixed

/-- Merge two active union-find roots `a` and `b` using small-to-large adjacency merging. -/
def uniteWebRoots
    (st : Array Nat × Array (Option Nat) × Array Nat × Array (Array Nat) × Array (Option Nat))
    (a b : Nat) :
    Array Nat × Array (Option Nat) × Array Nat × Array (Array Nat) × Array (Option Nat) :=
  let (p_, pre_, wts_, g_, fc_) := st
  let ra := ufFind p_ a
  let rb := ufFind p_ b
  if ra == rb then st
  else Id.run do
    let (keep, drop) :=
      if (g_.getD ra #[]).size ≥ (g_.getD rb #[]).size then (ra, rb) else (rb, ra)
    let p1 := p_.setIfInBounds drop keep
    let np := match pre_.getD keep none with | some x => some x | none => pre_.getD drop none
    let nf := match fc_.getD keep none with | some x => some x | none => fc_.getD drop none
    let mut g1 := g_
    for nb in g1.getD drop #[] do
      let rnb := ufFind p1 nb
      if rnb != keep then g1 := addEdge g1 keep rnb
    return (p1, pre_.setIfInBounds keep np,
      wts_.setIfInBounds keep (wts_.getD keep 0 + wts_.getD drop 0),
      g1, fc_.setIfInBounds keep nf)

/-- Greedily coalesce weighted `.mov` pairs across the 256-slot file with slice-offset and
low-slot pinning guards. -/
def coalesceWebsWith (gd : GraphData) (allowMulti allowFixedSlice : Bool)
    (kLim : Nat) : CoalResult :=
  let (wGrp0, wOff0, mems0, fixed0) := initSliceGroups gd
  let sorted := gd.copies.qsort fun a b =>
    if a.weight != b.weight then a.weight > b.weight
    else if a.isZext != b.isZext then a.isZext
    else a.deadSrc && !b.deadSrc
  let maxNbWt (p : Array Nat) (g : Array (Array Nat)) (wts : Array Nat) (w : Nat) : Nat :=
    Id.run do
      let mut mx := 0
      for nb in g.getD w #[] do
        let nw := wts.getD (ufFind p nb) 0
        if nw > mx then mx := nw
      return mx
  let maxNewNbWt (p : Array Nat) (g : Array (Array Nat)) (wts : Array Nat)
      (preW other : Nat) : Nat :=
    Id.run do
      let mut mx := 0
      for nb in g.getD other #[] do
        let rnb := ufFind p nb
        if rnb != preW && !(hasEdge g preW rnb) then
          let nw := wts.getD rnb 0
          if nw > mx then mx := nw
      return mx
  let (par, preC, wt, adj, hints, incHints, hintWts, maxPcW) := Id.run do
    let mut p := Array.range gd.numWebs
    let mut pre := gd.preColor
    let mut wts := gd.webWeight
    let mut mpw := if gd.webMaxPcW.size == gd.numWebs then gd.webMaxPcW else gd.webWeight
    let mut g := gd.adj
    let mut h : Array (Array Nat) := Array.replicate gd.numWebs #[]
    let mut ih : Array (Array Nat) := Array.replicate gd.numWebs #[]
    let mut hw : Array (Array (Nat × Nat)) := Array.replicate gd.numWebs #[]
    let mut wGrp := wGrp0
    let mut wOff := wOff0
    let mut gMems := mems0
    let mut fixedC := fixed0
    for c in sorted do
      let ru := ufFind p c.wd
      let rv := ufFind p c.wa
      if ru != rv then
        let gu := wGrp.getD ru ru
        let ou := wOff.getD ru 0
        let gv := wGrp.getD rv rv
        let ov := wOff.getD rv 0
        let mu := gMems.getD gu #[]
        let mv := gMems.getD gv #[]
        let isMulti := mu.size > 1 || mv.size > 1
        let multiOk :=
          if !allowMulti then
            !(gd.inMultiSlice.getD ru false) && !(gd.inMultiSlice.getD rv false)
          else
            if gu == gv then ou == ov else true
        let hasPre := (fixedC.getD ru none).isSome || (fixedC.getD rv none).isSome
        let fixedSliceOk := allowFixedSlice || !(hasPre && isMulti)
        let hotMultiOk :=
          !isMulti || c.isZext ||
          c.weight ≥ max (mpw.getD ru 0) (mpw.getD rv 0)
        let preOk := match pre.getD ru none, pre.getD rv none with
          | some p1, some p2 => p1 == p2
          | _, _ => true
        let noInt := !(hasEdge g ru rv)
        let pressOk := c.isZext || c.deadSrc || briggsOk g p ru rv kLim
        let plan0? :=
          if !multiOk || !fixedSliceOk || !hotMultiOk || !preOk || !noInt || !pressOk then none
          else planSliceCoalesce p g fixedC mu mv ru rv gu gv ou ov
        let plan? := match plan0? with
          | none => none
          | some newFixed =>
            let lowPinOk := Id.run do
              if !c.isZext then
                for (rw, cVal) in newFixed do
                  if cVal < 8 && (fixedC.getD rw none).isNone then
                    let r := ufFind p rw
                    if r == ru && (fixedC.getD rv none).isSome then
                      let nmx := maxNewNbWt p g wts rv ru
                      if nmx > 4 * max (wts.getD rv 0 + wts.getD ru 0) c.weight then
                        return false
                    else if r == rv && (fixedC.getD ru none).isSome then
                      let nmx := maxNewNbWt p g wts ru rv
                      if nmx > 4 * max (wts.getD ru 0 + wts.getD rv 0) c.weight then
                        return false
                    else
                      let nmx := maxNbWt p g wts r
                      if nmx > 4 * max (wts.getD r 0) c.weight then
                        return false
              return true
            if lowPinOk then some newFixed else none
        match plan? with
        | none =>
          if noInt then
            h := pushAt h ru rv
            h := pushAt h rv ru
            hw := pushAt hw ru (rv, c.weight)
            hw := pushAt hw rv (ru, c.weight)
        | some newFixed =>
          for (rw, cVal) in newFixed do
            fixedC := fixedC.setIfInBounds rw (some cVal)
          if gu == gv then
            let mpMerged := max (mpw.getD ru 0) (mpw.getD rv 0)
            let (p1, pre1, wts1, g1, fc1) := uniteWebRoots (p, pre, wts, g, fixedC) ru rv
            p := p1; pre := pre1; wts := wts1; g := g1; fixedC := fc1
            let keepR := ufFind p ru
            mpw := mpw.setIfInBounds keepR mpMerged
            let dropR := if keepR == ru then rv else ru
            gMems := gMems.modify gu fun ms =>
              ms.filter fun x => ufFind p x.1 != dropR || x.1 == keepR
          else
            let delta : Int := ou - ov
            let mut st := (p, pre, wts, g, fixedC)
            let mp0 := max (mpw.getD ru 0) (mpw.getD rv 0)
            st := uniteWebRoots st ru rv
            mpw := mpw.setIfInBounds (ufFind st.1 ru) mp0
            for (w1, o1) in mu do
              for (w2, o2) in mv do
                if o1 == o2 + delta then
                  let r1 := ufFind st.1 w1
                  let r2 := ufFind st.1 w2
                  let mpPair := max (mpw.getD r1 0) (mpw.getD r2 0)
                  st := uniteWebRoots st w1 w2
                  mpw := mpw.setIfInBounds (ufFind st.1 w1) mpPair
            let (p1, pre1, wts1, g1, fc1) := st
            p := p1; pre := pre1; wts := wts1; g := g1; fixedC := fc1
            let mut merged : Array (Nat × Int) := #[]
            let mut seen : Array Nat := #[]
            for (w1, o1) in mu do
              let rw := ufFind p w1
              if !seen.contains rw then
                seen := seen.push rw
                wGrp := wGrp.setIfInBounds rw gu
                wOff := wOff.setIfInBounds rw o1
                merged := merged.push (rw, o1)
            for (w2, o2) in mv do
              let rw := ufFind p w2
              let o2' := o2 + delta
              if !seen.contains rw then
                seen := seen.push rw
                wGrp := wGrp.setIfInBounds rw gu
                wOff := wOff.setIfInBounds rw o2'
                merged := merged.push (rw, o2')
            gMems := gMems.setIfInBounds gu merged
            gMems := gMems.setIfInBounds gv #[]
    for (u, v) in gd.prefHints do
      let ru := ufFind p u
      let rv := ufFind p v
      if ru != rv && !(hasEdge g ru rv) then
        h := pushAt h ru rv
        h := pushAt h rv ru
        ih := pushAt ih ru rv
        ih := pushAt ih rv ru
    let mut flatP := Array.replicate gd.numWebs 0
    for w in [:gd.numWebs] do
      flatP := flatP.setIfInBounds w (ufFind p w)
    let mut flatG : Array (Array Nat) := Array.replicate gd.numWebs #[]
    for w in [:gd.numWebs] do
      if flatP.getD w w == w then
        let mut nbs : Array Nat := #[]
        for nb in g.getD w #[] do
          let rnb := flatP.getD nb nb
          if rnb != w && !nbs.contains rnb then nbs := nbs.push rnb
        flatG := flatG.setIfInBounds w nbs
    return (flatP, pre, wts, flatG, h, ih, hw, mpw)
  ⟨par, preC, wt, adj, hints, incHints, hintWts, maxPcW⟩

/-- A coloring unit: either a single coalesced web or a contiguous multi-slot slice group. -/
structure ColorUnit where
  members : Array (Nat × Nat)
  weight : Nat
  deg : Nat
  repId : Nat

/-- Group overlapping multi-slot slices into offset-consistent `ColorUnit`s. -/
def buildColorUnits (gd : GraphData) (cr : CoalResult) : Option (Array ColorUnit) :=
  let (gPar, gOff, ok) := Id.run do
    let mut gp := Array.range gd.numWebs
    let mut goff : Array Int := Array.replicate gd.numWebs 0
    let mut valid := true
    for sl in gd.slices do
      if sl.size ≥ 2 then
        let w0 := ufFind cr.par (sl.getD 0 0)
        for i in [1 : sl.size] do
          let wi := ufFind cr.par (sl.getD i 0)
          let (r0, o0) := findSliceOffFuel gp.size gp goff w0 0
          let (ri, oi) := findSliceOffFuel gp.size gp goff wi 0
          let delta : Int := o0 + (i : Int) - oi
          if r0 == ri then
            if delta != 0 then valid := false
          else
            gp := gp.setIfInBounds ri r0
            goff := goff.setIfInBounds ri delta
    return (gp, goff, valid)
  if !ok then none
  else
    let grouped := Id.run do
      let mut buckets : Array (Array (Nat × Int)) := Array.replicate gd.numWebs #[]
      for w in [:gd.numWebs] do
        if cr.par.getD w w == w then
          let (r, o) := findSliceOffFuel gPar.size gPar gOff w 0
          buckets := pushAt buckets r (w, o)
      let mut units : Array ColorUnit := #[]
      for r in [:gd.numWebs] do
        let b := buckets.getD r #[]
        if b.size > 0 then
          let mut minOff : Int := (b.getD 0 (0, 0)).2
          for (_, o) in b do
            if o < minOff then minOff := o
          let mut mems : Array (Nat × Nat) := Array.mkEmpty b.size
          let mut totW := 0
          let mut totD := 0
          for (w, o) in b do
            mems := mems.push (w, (o - minOff).toNat)
            totW := totW + cr.weight.getD w 0
            totD := totD + (cr.adj.getD w #[]).size
          units := units.push ⟨mems, totW, totD, r⟩
      return units
    some grouped

/-- Check whether assigning `base + off` to every `(w, off) ∈ mems` avoids all colored neighbors. -/
def baseValid (cr : CoalResult) (colors : Array (Option Nat))
    (mems : Array (Nat × Nat)) (base : Nat) : Bool :=
  mems.all fun (w, off) =>
    let c := base + off
    (cr.adj.getD w #[]).all fun rnb =>
      colors.getD rnb none != some c

/-- Weighted greedy graph coloring packing the hottest loop-weighted non-constant webs into
low slots `0..4` / `0..7` first (`Pass 2`), then assigning dedicated exclusive slots for repeated
pure constants (`Pass 2.5`). -/
def colorUnitsWith (gd : GraphData) (cr : CoalResult) (units : Array ColorUnit)
    (unitConst : Array (Option UInt64)) (useConstPool preferHintsFirst : Bool) :
    Option (Array Nat × UInt64) :=
  let sortedIdx := (Array.range units.size).qsort fun i j =>
    let a := units.getD i ⟨#[], 0, 0, 0⟩
    let b := units.getD j ⟨#[], 0, 0, 0⟩
    let wa := a.weight * max b.members.size 1
    let wb := b.weight * max a.members.size 1
    if wa != wb then wa > wb
    else if a.weight != b.weight then a.weight > b.weight
    else if a.deg != b.deg then a.deg > b.deg
    else a.repId < b.repId
  let hotConsts : Array UInt64 := Id.run do
    if !useConstPool then return #[]
    let mut vals : Array UInt64 := #[]
    let mut cnts : Array Nat := #[]
    let mut wts : Array Nat := #[]
    for idx in [:units.size] do
      let u := units.getD idx ⟨#[], 0, 0, 0⟩
      if u.members.size == 1 then
        if let some c := unitConst.getD idx none then
          match vals.findIdx? (· == c) with
          | some k =>
            cnts := cnts.setIfInBounds k ((cnts.getD k 0) + 1)
            wts := wts.setIfInBounds k ((wts.getD k 0) + u.weight)
          | none =>
            vals := vals.push c
            cnts := cnts.push 1
            wts := wts.push u.weight
    let mut cands : Array (Nat × UInt64) := #[]
    for i in [:vals.size] do
      if cnts.getD i 0 ≥ 2 then
        cands := cands.push (wts.getD i 0, vals.getD i 0)
    let sc := cands.qsort fun (w1, c1) (w2, c2) => if w1 != w2 then w1 > w2 else c1 < c2
    let mut out : Array UInt64 := #[]
    for i in [:min 6 sc.size] do
      out := out.push (sc.getD i (0, 0)).2
    return out
  let isHotConstUnit (ui : Nat) : Bool :=
    if !useConstPool || hotConsts.isEmpty then false
    else
      let u := units.getD ui ⟨#[], 0, 0, 0⟩
      if u.members.size != 1 then false
      else match unitConst.getD ui none with
        | some c => hotConsts.contains c
        | none => false
  Id.run do
    let mut colors : Array (Option Nat) := Array.replicate gd.numWebs none
    let mut constMask : UInt64 := 0
    let mut usedNonConstMask : UInt64 := 0
    let mut ok := true
    for ui in sortedIdx do
      let u := units.getD ui ⟨#[], 0, 0, 0⟩
      let mut fixedBase : Option Nat := none
      for (w, off) in u.members do
        match cr.preColor.getD w none with
        | some p =>
          if p < off then ok := false
          else
            let b := p - off
            match fixedBase with
            | none => fixedBase := some b
            | some b0 => if b0 != b then ok := false
        | none => pure ()
      match fixedBase with
      | some b =>
        if !(baseValid cr colors u.members b) then ok := false
        else
          for (w, off) in u.members do
            let c := b + off
            colors := colors.setIfInBounds w (some c)
            if c < 64 then usedNonConstMask := usedNonConstMask ||| (1 <<< UInt64.ofNat c)
      | none => pure ()
    if !ok then return none
    let mkMasks (u : ColorUnit) (cs : Array (Option Nat)) : UInt64 × Bool := Id.run do
      let mut fm : UInt64 := 0
      let mut hh := false
      for (w, off) in u.members do
        for rnb in cr.adj.getD w #[] do
          match cs.getD rnb none with
          | some nc =>
            if nc ≥ off then
              let fb := nc - off
              if fb < 64 then fm := fm ||| (1 <<< UInt64.ofNat fb)
              else hh := true
          | none => pure ()
      return (fm, hh)
    for ui in sortedIdx do
      let u := units.getD ui ⟨#[], 0, 0, 0⟩
      let firstW := (u.members.getD 0 (0, 0)).1
      if (colors.getD firstW none).isNone && !(isHotConstUnit ui) then
        let mut maxOff := 0
        for (_, off) in u.members do
          if off > maxOff then maxOff := off
        let span := maxOff + 1
        let mut incPrefs : Array Nat := #[]
        let mut hotPrefs : Array Nat := #[]
        let mut coldPrefs : Array Nat := #[]
        let mut anyHintW := false
        let mut uMaxPcW := 0
        for (w, _) in u.members do
          uMaxPcW := max uMaxPcW (cr.maxPcW.getD w 0)
        for (w, off) in u.members do
          for hw in cr.incHints.getD w #[] do
            let rhw := cr.par.getD hw hw
            if let some hc := colors.getD rhw none then
              if hc ≥ off then
                let b := hc - off
                if !incPrefs.contains b then incPrefs := incPrefs.push b
          let hws := cr.hintWeights.getD w #[]
          if !hws.isEmpty then
            anyHintW := true
            for (hw, wt) in hws do
              let rhw := cr.par.getD hw hw
              if let some hc := colors.getD rhw none then
                if hc ≥ off then
                  let b := hc - off
                  if wt ≥ uMaxPcW && wt * 8 ≥ u.weight then
                    if !hotPrefs.contains b then hotPrefs := hotPrefs.push b
                  else
                    if !coldPrefs.contains b then coldPrefs := coldPrefs.push b
          else if !anyHintW then
            for hw in cr.hints.getD w #[] do
              let rhw := cr.par.getD hw hw
              if let some hc := colors.getD rhw none then
                if hc ≥ off then
                  let b := hc - off
                  if !hotPrefs.contains b then hotPrefs := hotPrefs.push b
        let (forbMask, hasHigh) := mkMasks u colors
        let isValidB (b : Nat) : Bool :=
          if b < 64 then (forbMask &&& (1 <<< (UInt64.ofNat b))) == 0
          else if !hasHigh then true
          else baseValid cr colors u.members b
        let bestIn (ps : Array Nat) (maxEnd : Nat) : Option Nat := Id.run do
          let mut best : Option Nat := none
          for b in ps do
            if b + span ≤ maxEnd && isValidB b then
              match best with
              | none => best := some b
              | some b0 => if b < b0 then best := some b
          return best
        let lim := gd.numWebs + span + 16
        let pickBase : Option Nat := Id.run do
          if let some b := bestIn incPrefs 64 then return some b
          if preferHintsFirst then
            if let some b := bestIn hotPrefs 64 then return some b
            if let some b := bestIn coldPrefs 64 then return some b
          if let some b := bestIn hotPrefs 5 then return some b
          if let some b := bestIn coldPrefs 5 then return some b
          if let some b := bestIn hotPrefs 8 then return some b
          for b in [:5] do
            if b + span ≤ 5 && isValidB b then return some b
          if let some b := bestIn hotPrefs 16 then return some b
          if let some b := bestIn coldPrefs 8 then return some b
          for b in [5:8] do
            if b + span ≤ 8 && isValidB b then return some b
          if let some b := bestIn coldPrefs 16 then return some b
          for b in [8:16] do
            if b + span ≤ 16 && isValidB b then return some b
          if let some b := bestIn hotPrefs 64 then return some b
          if let some b := bestIn coldPrefs 64 then return some b
          for b in [16:64] do
            if b + span ≤ 64 && isValidB b then return some b
          if let some b := bestIn hotPrefs lim then return some b
          if let some b := bestIn coldPrefs lim then return some b
          for b in [:lim] do
            if isValidB b then return some b
          return none
        match pickBase with
        | none => ok := false
        | some b =>
          for (w, off) in u.members do
            let c := b + off
            colors := colors.setIfInBounds w (some c)
            if c < 64 then usedNonConstMask := usedNonConstMask ||| (1 <<< UInt64.ofNat c)
    if useConstPool && hotConsts.size > 0 then
      let mut constSlot : Array (Option UInt64) := Array.replicate 64 none
      for ui in sortedIdx do
        let u := units.getD ui ⟨#[], 0, 0, 0⟩
        let firstW := (u.members.getD 0 (0, 0)).1
        if u.members.size == 1 && (colors.getD firstW none).isNone then
          if let some c := unitConst.getD ui none then
            if hotConsts.contains c then
              let (fm, hh) := mkMasks u colors
              let isV (b : Nat) : Bool :=
                if b < 64 then (fm &&& (1 <<< UInt64.ofNat b)) == 0
                else if !hh then true
                else baseValid cr colors u.members b
              let mut picked : Option Nat := none
              for b in [:64] do
                if picked.isNone && constSlot.getD b none == some c && isV b then
                  picked := some b
              if picked.isNone then
                for b in [:64] do
                  if picked.isNone && (constSlot.getD b none).isNone &&
                      (usedNonConstMask &&& (1 <<< UInt64.ofNat b)) == 0 && isV b then
                    picked := some b
              if picked.isNone then
                let lim := max 64 (gd.numWebs + 16)
                for b in [8:lim] do
                  if picked.isNone && isV b then picked := some b
                if picked.isNone then
                  for b in [:8] do
                    if picked.isNone && isV b then picked := some b
              match picked with
              | none => ok := false
              | some b =>
                if b < 64 && (constSlot.getD b none).isNone &&
                    (usedNonConstMask &&& (1 <<< UInt64.ofNat b)) == 0 then
                  constSlot := constSlot.setIfInBounds b (some c)
                  constMask := constMask ||| (1 <<< UInt64.ofNat b)
                for (w, off) in u.members do
                  colors := colors.setIfInBounds w (some (b + off))
    if !ok then return none
    let mut out := Array.replicate gd.numWebs 0
    for w in [:gd.numWebs] do
      let rw := cr.par.getD w w
      out := out.setIfInBounds w ((colors.getD rw none).getD 0)
    return some (out, constMask)

/-- Pick the smallest physical slot not appearing in `used` (up to `used.size + 1`). -/
def firstFreeColor (used : Array Nat) : Nat :=
  let rec loop (fuel c : Nat) : Nat :=
    match fuel with
    | 0 => c
    | f + 1 => if used.contains c then loop f (c + 1) else c
  loop (used.size + 2) 0

/-- Virtual-level copy/constant folding decision for one instruction. -/
inductive FoldKind where
  | keep
  | dead
  | skipBr
  | foldJmp (tgt : UInt32)
  | foldConst (imm : UInt64)
  | foldSpec (spec : Instr)
  deriving BEq, Inhabited

/-- Check whether instruction `ins` specialized by `fk` still dynamically reads virtual slot `u`. -/
def virtReads (fns : Array FnInfo) (fn : FnInfo) (ins : Instr) (fk : FoldKind)
    (u : Nat) : Bool :=
  match fk with
  | .dead | .skipBr | .foldJmp _ | .foldConst _ => false
  | .foldSpec spec => !(forEachUse fns fn spec (· != u))
  | .keep => !(forEachUse fns fn ins (· != u))

/-- Step backward past un-targeted address-mode `Fuse` setup ops so materialized `.movi` prefixes
don't split superinstructions. -/
def adjustFuseRootSp (slice : Array Instr) (isJumpTgt : Array Bool)
    (vcSparse : Array (Array (Nat × UInt64))) (sd0 : Nat) (imm : UInt64) (m : Nat) : Nat :=
  let canBack (p : Nat) : Bool :=
    p > 0 && !(isJumpTgt.getD p false) &&
    (spGet (vcSparse.getD (p - 1) #[]) sd0 == some imm) &&
    isFuseSetupOp (slice.getD (p - 1) .trap)
  if isFuseRootOp (slice.getD m .trap) then
    Id.run do
      let mut cur := m
      for _ in [:3] do
        if canBack cur then cur := cur - 1
      return cur
  else m

/-- Specialize a `CoreOp` when one operand is a known virtual constant. -/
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

/-- Specialize an `OptOp` (`cmp → cmpi`) when one operand is a known virtual constant. -/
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

/-- Untrusted virtual-level analysis: reachability, constants, Fuse-safe specialization, and
loop-safe `movi` sinking plan. -/
structure VirtPlan where
  reach : Array Bool
  vConst : Array (Array (Option UInt64))
  foldKind : Array FoldKind
  sinkStart : Array Bool
  matBefore : Array (Array (Nat × UInt64))

/-- Compute `VirtPlan` for `(fns, fn, slice, liveIn, pcWeights)` using sparse constant rows. -/
def analyzeVirtCopyProp (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (pcWeights : Array Nat) (allowSinking : Bool) : VirtPlan :=
  let n := slice.size
  let entry := fn.entry.toNat
  let (isJumpTgt, isLoopHdr, inDeg) := Id.run do
    let mut jt := Array.replicate n false
    let mut lh := Array.replicate n false
    let mut idg := Array.replicate n 0
    for k in [:n] do
      let ins := slice.getD k .trap
      for s in instrSuccs entry n k ins do
        if s < n then idg := idg.setIfInBounds s (idg.getD s 0 + 1)
      if let some tgt := instrTgt? ins then
        if entry ≤ tgt.toNat then
          let t := tgt.toNat - entry
          if t < n then
            jt := jt.setIfInBounds t true
            if t ≤ k then lh := lh.setIfInBounds t true
    return (jt, lh, idg)
  let (reach, vcSparse) :=
    if n == 0 then (#[], #[])
    else Id.run do
      let mut r := (Array.replicate n false).setIfInBounds 0 true
      let mut dirty := (Array.replicate n false).setIfInBounds 0 true
      let mut vc : Array (Array (Nat × UInt64)) := Array.replicate n #[]
      for _pass in [:64] do
        let mut anyD := false
        for k in [:n] do
          if r.getD k false && dirty.getD k false then
            dirty := dirty.setIfInBounds k false
            let ins := slice.getD k .trap
            let row := vc.getD k #[]
            let vcf (s : Slot) := spGet row s.toNat
            let outVC := nextOutVCSp fns row ins
            let cDir := constBranchDir vcf ins
            let ss :=
              if cDir == some true then
                match instrTgt? ins with | some tgt => [tgt.toNat - entry] | none => []
              else if cDir == some false then
                if k + 1 < n then [k + 1] else []
              else instrSuccs entry n k ins
            for s in ss do
              if s < n && s != 0 then
                let sLive := liveIn.getD s #[]
                if !(r.getD s false) then
                  r := r.setIfInBounds s true
                  dirty := dirty.setIfInBounds s true
                  anyD := true
                  vc := vc.setIfInBounds s (outVC.filter fun (v, _) => sLive.getD v false)
                else
                  let cur := vc.getD s #[]
                  vc := vc.setIfInBounds s #[]
                  let (mVC, c1) := meetVCSp cur outVC sLive
                  vc := vc.setIfInBounds s mVC
                  if c1 then
                    dirty := dirty.setIfInBounds s true
                    anyD := true
        if !anyD then break
      return (r, vc)
  let foldKind : Array FoldKind := Id.run do
    let mut fk := Array.replicate n FoldKind.keep
    for k in [:n] do
      if !(reach.getD k false) then fk := fk.setIfInBounds k .dead
      else
        let ins := slice.getD k .trap
        let vcf (s : Slot) := spGet (vcSparse.getD k #[]) s.toNat
        match constBranchDir vcf ins with
        | some false => fk := fk.setIfInBounds k .skipBr
        | some true => fk := fk.setIfInBounds k (.foldJmp ((instrTgt? ins).getD 0))
        | none =>
          match evalConstInstr vcf ins with
          | some imm => fk := fk.setIfInBounds k (.foldConst imm)
          | none =>
            let noCmpSpec : Bool :=
              match ins with
              | .opt (.cmp o d _ _ _) =>
                k + 1 < n && !(isJumpTgt.getD (k + 1) false) &&
                (o == 2 || o == 3 || o == 4 || o == 5) &&
                match slice.getD (k + 1) .trap with | .core (.bnez c' _) => c' == d | _ => false
              | _ => false
            let spec : FoldKind :=
              match ins with
              | .core c => specializeCoreOp vcf c
              | .opt o => specializeOptOp vcf noCmpSpec o
              | .amode _ => .keep
              | .fbr _ => .keep
            fk := fk.setIfInBounds k spec
    return fk
  let (sinkStart, matBefore) := Id.run do
    let mut ss := Array.replicate n false
    let mut mb : Array (Array (Nat × UInt64)) := Array.replicate n #[]
    if !allowSinking then return (ss, mb)
    for k in [:n] do
      if let .foldConst imm := foldKind.getD k .keep then
        let ins := slice.getD k .trap
        if let some sd0 := instrDef0? ins then
          if k + 1 < n && (liveIn.getD (k + 1) #[]).getD sd0.toNat false then
            let kw := pcWeights.getD k 1
            let mut vis := Array.replicate n false
            let mut q : Array Nat := #[k + 1]
            vis := vis.setIfInBounds (k + 1) true
            let mut qi := 0
            let mut matPCs : Array Nat := #[]
            let mut ok := true
            for _ in [:n] do
              if !(qi < q.size && ok) then break
              let m := q.getD qi 0
              qi := qi + 1
              if !(reach.getD m false) || !((liveIn.getD m #[]).getD sd0.toNat false) then
                pure ()
              else if spGet (vcSparse.getD m #[]) sd0.toNat != some imm then
                ok := false
              else if virtReads fns fn (slice.getD m .trap) (foldKind.getD m .keep) sd0.toNat then
                let mr := adjustFuseRootSp slice isJumpTgt vcSparse sd0.toNat imm m
                if mr ≤ k || pcWeights.getD mr 1 > kw || isLoopHdr.getD mr false ||
                    inDeg.getD mr 0 > 1 then
                  ok := false
                else if !matPCs.contains mr then
                  matPCs := matPCs.push mr
              else if isDefSlot fns (slice.getD m .trap) sd0.toNat then
                pure ()
              else
                let mins := slice.getD m .trap
                let succs : List Nat := match foldKind.getD m .keep with
                  | .foldJmp tgt => [tgt.toNat - entry]
                  | .skipBr => if m + 1 < n then [m + 1] else []
                  | _ => instrSuccs entry n m mins
                for s in succs do
                  if s < n && reach.getD s false && (liveIn.getD s #[]).getD sd0.toNat false then
                    let needMat := pcWeights.getD s 1 > kw || isLoopHdr.getD s false ||
                      inDeg.getD s 0 > 1 ||
                      spGet (vcSparse.getD s #[]) sd0.toNat != some imm
                    if needMat then
                      let isJmpOnly := succs.length == 1 && match foldKind.getD m .keep with
                        | .foldJmp _ => true
                        | _ => (isJmp? mins).isSome
                      if isJmpOnly && m > k && pcWeights.getD m 1 ≤ kw &&
                          !(isLoopHdr.getD m false) && inDeg.getD m 0 ≤ 1 then
                        if !matPCs.contains m then matPCs := matPCs.push m
                      else ok := false
                    else if !(vis.getD s false) then
                      vis := vis.setIfInBounds s true
                      q := q.push s
            if ok && !(matPCs.contains (k + 1)) then
              let mut matW := 0
              for m in matPCs do matW := matW + pcWeights.getD m 1
              if matPCs.size == 0 || (matPCs.size == 1 && matW ≤ kw) || matW < kw then
                ss := ss.setIfInBounds k true
                for m in matPCs do
                  let cur := mb.getD m #[]
                  if !cur.any (fun (v, _) => v == sd0.toNat) then
                    mb := mb.setIfInBounds m (cur.push (sd0.toNat, imm))
    return (ss, mb)
  ⟨reach, #[], foldKind, sinkStart, matBefore⟩

/-- Build `unitConst` annotations (`some c` if a unit's webs are purely defined
by `foldConst c`). -/
def computeUnitConsts (fns : Array FnInfo) (slice : Array Instr) (wi : WebInfo) (gd : GraphData)
    (cr : CoalResult) (units : Array ColorUnit) (vp : VirtPlan) : Array (Option UInt64) :=
  let n := slice.size
  let numW := wi.numWebs
  let webConst : Array (Option UInt64) := Id.run do
    let mut vals : Array (Option UInt64) := Array.replicate numW none
    let mut bad := Array.replicate numW false
    for w in [:numW] do
      if (gd.preColor.getD w none).isSome || gd.inMultiSlice.getD w false then
        let rw := cr.par.getD w w
        bad := bad.setIfInBounds rw true
    for k in [:n] do
      if k + 1 < n then
        let ins := slice.getD k .trap
        let wrowN := wi.webAt.getD (k + 1) #[]
        match isIncjlt? ins with
        | some i =>
          let w1 := wrowN.getD i.toNat 0
          if w1 > 0 then bad := bad.setIfInBounds (cr.par.getD (w1 - 1) (w1 - 1)) true
        | none =>
          match instrCallInfo? ins with
          | some (fnIdx, _, retBase) =>
            if let some callee := fns[fnIdx.toNat]? then
              for i in [:callee.retCount.toNat] do
                let w1 := wrowN.getD (retBase.toNat + i) 0
                if w1 > 0 then bad := bad.setIfInBounds (cr.par.getD (w1 - 1) (w1 - 1)) true
          | none =>
            if let some sd1 := instrDef1? ins then
              let w1 := wrowN.getD sd1.toNat 0
              if w1 > 0 then bad := bad.setIfInBounds (cr.par.getD (w1 - 1) (w1 - 1)) true
            if let some sd0 := instrDef0? ins then
              let w1 := wrowN.getD sd0.toNat 0
              if w1 > 0 then
                let rw := cr.par.getD (w1 - 1) (w1 - 1)
                match vp.foldKind.getD k .keep with
                | .foldConst imm =>
                  match vals.getD rw none with
                  | none => vals := vals.setIfInBounds rw (some imm)
                  | some c0 => if c0 != imm then bad := bad.setIfInBounds rw true
                | _ => bad := bad.setIfInBounds rw true
    for w in [:numW] do
      if bad.getD w false then vals := vals.setIfInBounds w none
    return vals
  units.map fun u =>
    if u.members.size == 1 then
      let (w, _) := u.members.getD 0 (0, 0)
      webConst.getD w none
    else none

/-- Inner parameterized slot allocator taking an optional precomputed `VirtPlan`. -/
def allocFnWithPlan (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) (wi : WebInfo) (gd : GraphData)
    (vp? : Option VirtPlan) (pcWeights : Array Nat)
    (useCopyProp useConstPool allowSinking preferHintsFirst : Bool)
    (allowMulti allowFixedSlice : Bool) (kLim : Nat) : Option AllocOut :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let vp :=
    if !useCopyProp then ⟨#[], #[], #[], #[], #[]⟩
    else match vp? with
      | some p => p
      | none =>
        let pw := if pcWeights.size == n then pcWeights else computePcWeights fn.entry.toNat slice
        analyzeVirtCopyProp fns fn slice liveIn pw allowSinking
  let cr := coalesceWebsWith gd allowMulti allowFixedSlice kLim
  match buildColorUnits gd cr with
  | none => none
  | some units =>
    let uConsts := if useCopyProp && useConstPool then
      computeUnitConsts fns slice wi gd cr units vp else #[]
    match colorUnitsWith gd cr units uConsts useConstPool preferHintsFirst with
    | none => none
    | some (col, constMask) =>
      let cmap := Id.run do
        let mut cm : Array (Array Slot) := Array.mkEmpty n
        for k in [:n] do
          let wrow := wi.webAt.getD k #[]
          let mut crow := Array.replicate ns (0 : Slot)
          for v in wi.liveVars.getD k #[] do
            let w1 := wrow.getD v 0
            if w1 > 0 then
              let c := col.getD (w1 - 1) 0
              crow := crow.setIfInBounds v (UInt16.ofNat c)
          cm := cm.push crow
        return cm
      let (pre, pcMap) := Id.run do
        let mut pfxChunks : Array (Array Instr) := Array.mkEmpty n
        let mut bodyChunks : Array (Option Instr) := Array.mkEmpty n
        for k in [:n] do
          let ins := slice.getD k .trap
          let row := cmap.getD k #[]
          let fk := if useCopyProp then vp.foldKind.getD k .keep else .keep
          let sinkIt := useCopyProp && vp.sinkStart.getD k false
          let deadSkip :=
            match fk with
            | .dead | .skipBr => true
            | .foldConst _ =>
              k + 1 < n && (sinkIt ||
                match instrDef0? ins with
                | some sd0 => !((liveIn.getD (k + 1) #[]).getD sd0.toNat false)
                | none => false)
            | _ =>
              match isCopyInstr ins with
              | some (d, a) =>
                if k + 1 < n then
                  let nextLive := liveIn.getD (k + 1) #[]
                  let nextRow := cmap.getD (k + 1) #[]
                  !(nextLive.getD d.toNat false) ||
                    nextRow.getD d.toNat 0 == row.getD a.toNat 0
                else false
              | none => false
          if deadSkip then
            pfxChunks := pfxChunks.push #[]
            bodyChunks := bodyChunks.push none
          else
            let mut pref : Array Instr := #[]
            if useCopyProp then
              let mut seenP : Array Slot := #[]
              for (v, imm) in vp.matBefore.getD k #[] do
                let pv := row.getD v 0
                if !seenP.contains pv then
                  seenP := seenP.push pv
                  pref := pref.push (.core (.movi pv imm))
            let liveNextRow := if k + 1 < n then cmap.getD (k + 1) #[] else #[]
            let liveNextVars := if k + 1 < n then wi.liveVars.getD (k + 1) #[] else #[]
            let liveNextB := if k + 1 < n then liveIn.getD (k + 1) #[] else #[]
            let mkUsedThru : Unit → Array Nat := fun () => Id.run do
              let mut u : Array Nat := Array.mkEmpty liveNextVars.size
              for v in liveNextVars do
                if !(isDefSlot fns ins v) then
                  u := u.push (row.getD v 0).toNat
              if constMask != 0 then
                for p in [:64] do
                  if (constMask &&& (1 <<< UInt64.ofNat p)) != 0 then
                    u := u.push p
              return u
            let mut d0 : Slot := 0
            let mut d1 : Slot := 0
            let mut argB : Slot := 0
            let mut retB : Slot := 0
            let mut resB : Slot := 0
            let srcIns : Instr := match fk with
              | .foldConst imm => .core (.movi ((instrDef0? ins).getD 0) imm)
              | .foldJmp tgt => .core (.jmp tgt)
              | .foldSpec sp => sp
              | _ => ins
            match isIncjlt? srcIns with
            | some i =>
              d0 := row.getD i.toNat 0
            | none =>
              match instrCallInfo? srcIns with
              | some (fnIdx, argBase, retBase) =>
                if let some callee := fns[fnIdx.toNat]? then
                  argB := if callee.arity.toNat == 0 then 0 else row.getD argBase.toNat 0
                  let rc := callee.retCount.toNat
                  if rc == 0 then
                    retB := 0
                  else if rc == 1 then
                    if liveNextB.getD retBase.toNat false then
                      retB := liveNextRow.getD retBase.toNat 0
                    else
                      retB := UInt16.ofNat (firstFreeColor (mkUsedThru ()))
                  else
                    match gd.retSliceBaseWeb.getD k none with
                    | some w0 => retB := UInt16.ofNat (col.getD w0 0)
                    | none => retB := 0
              | none =>
                match isRet? srcIns with
                | some resBase =>
                  resB := if fn.retCount.toNat == 0 then 0 else row.getD resBase.toNat 0
                | none =>
                  match instrDef1? srcIns, instrDef0? srcIns with
                  | some sd1, some sd0 =>
                    let l0 := liveNextB.getD sd0.toNat false
                    let l1 := liveNextB.getD sd1.toNat false
                    if sd0 == sd1 then
                      let c := if l1 then liveNextRow.getD sd1.toNat 0
                        else UInt16.ofNat (firstFreeColor (mkUsedThru ()))
                      d0 := c
                      d1 := c
                    else
                      let usedThru := if l0 && l1 then #[] else mkUsedThru ()
                      let c0 := if l0 then (liveNextRow.getD sd0.toNat 0).toNat
                        else
                          let excl := if l1 then
                            usedThru.push (liveNextRow.getD sd1.toNat 0).toNat
                          else usedThru
                          firstFreeColor excl
                      let c1 := if l1 then (liveNextRow.getD sd1.toNat 0).toNat
                        else firstFreeColor (usedThru.push c0)
                      d0 := UInt16.ofNat c0
                      d1 := UInt16.ofNat c1
                  | none, some sd0 =>
                    if liveNextB.getD sd0.toNat false then
                      d0 := liveNextRow.getD sd0.toNat 0
                    else
                      d0 := UInt16.ofNat (firstFreeColor (mkUsedThru ()))
                  | _, _ => pure ()
            let ins' := remapSlots (fun s => row.getD s.toNat 0) d0 d1 argB retB resB srcIns
            pfxChunks := pfxChunks.push pref
            bodyChunks := bodyChunks.push (some ins')
        let buildFlat (px : Array (Array Instr)) (bd : Array (Option Instr)) (reach : Array Bool) :
            Array Instr × Array Nat := Id.run do
          let mut out : Array Instr := Array.mkEmpty n
          let mut pm := Array.replicate n 0
          for k in [:n] do
            let off := if reach.getD k true then out.size else 0
            pm := pm.setIfInBounds k off
            for p in px.getD k #[] do out := out.push p
            if let some ins' := bd.getD k none then out := out.push ins'
          return (out, pm)
        let (out0, pm0) := buildFlat pfxChunks bodyChunks
          (if useCopyProp then vp.reach else Array.replicate n true)
        if !useCopyProp || out0.size == 0 then
          return (out0, pm0)
        let maxR0 := Id.run do
          let mut mx := fn.arity.toNat
          for ins' in out0 do mx := max mx (slotReqOf fns fn.retCount.toNat ins')
          return max mx 1
        let fn'0 : FnInfo := { fn with numSlots := UInt16.ofNat maxR0 }
        let cert0 := computeCopyPropCert fns fn fn'0 slice out0 liveIn cmap pm0
        let mut pfx1 := pfxChunks
        let mut bd1 := bodyChunks
        for k in [:n] do
          if cert0.reach.getD k false then
            let pc := cert0.pConst.getD k #[]
            let pe := cert0.pEq.getD k #[]
            let curP := pfx1.getD k #[]
            if curP.size > 0 then
              let mut filtered : Array Instr := Array.mkEmpty curP.size
              let mut pcCur := pc
              for p in curP do
                match isMovI? p with
                | some (d0, imm) =>
                  if pcCur.getD d0.toNat none != some imm then
                    filtered := filtered.push p
                    pcCur := pcCur.setIfInBounds d0.toNat (some imm)
                | none => filtered := filtered.push p
              pfx1 := pfx1.setIfInBounds k filtered
            if (pfx1.getD k #[]).size == 0 && k + 1 < n then
              if let some ins' := bd1.getD k none then
                let origIns := slice.getD k .trap
                let nextLive := liveIn.getD (k + 1) #[]
                let nextRow := cmap.getD (k + 1) #[]
                match isMovI? ins' with
                | some (d0, imm) =>
                  if pc.getD d0.toNat none == some imm then
                    let dropOk := match instrDef0? origIns with
                      | some sd0 =>
                        !(nextLive.getD sd0.toNat false) || nextRow.getD sd0.toNat 0 == d0
                      | none => false
                    if dropOk then bd1 := bd1.setIfInBounds k none
                | none =>
                  if let some (d0, ca) := isCopyInstr ins' then
                    if d0 == ca || pe.getD d0.toNat none == some ca ||
                        pe.getD ca.toNat none == some d0 then
                      let dropOk := match isCopyInstr origIns with
                        | some (d, _) =>
                          !(nextLive.getD d.toNat false) || nextRow.getD d.toNat 0 == d0
                        | none => false
                      if dropOk then bd1 := bd1.setIfInBounds k none
        return buildFlat pfx1 bd1 cert0.reach
      let maxReq := Id.run do
        let mut mx := fn.arity.toNat
        for k in [:n] do
          let crow := cmap.getD k #[]
          for v in wi.liveVars.getD k #[] do
            mx := max mx ((crow.getD v 0).toNat + 1)
        for ins' in pre do
          mx := max mx (slotReqOf fns fn.retCount.toNat ins')
        return mx
      if maxReq < 65536 then
        some ⟨UInt16.ofNat maxReq, cmap, pre, pcMap⟩
      else
        none

/-- Untrusted per-function slot allocator: computes loop-weighted live-range coloring,
VM constant-slot reuse, forward copy/constant folding, `movi` sinking, and copy coalescing
across the 256-slot file, cascading conservatively on validation fallback. -/
def allocFn (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
    (liveIn : Array (Array Bool)) : Option AllocOut :=
  let pcWeights := computePcWeights fn.entry.toNat slice
  let wi := buildWebs fns fn slice liveIn
  let gd := buildGraph fns fn slice liveIn wi pcWeights
  let vpSink := analyzeVirtCopyProp fns fn slice liveIn pcWeights true
  let tryMode (vp? : Option VirtPlan) (ucp ucpool sink phf am af : Bool)
      (kLim : Nat) (needPack : Bool) : Option AllocOut :=
    match allocFnWithPlan fns fn slice liveIn wi gd vp? pcWeights
        ucp ucpool sink phf am af kLim with
    | some out =>
      if (!needPack || out.newNumSlots.toNat < 256) &&
          checkFnSlotAlloc fns fn out.newNumSlots slice liveIn out.cmap out.pre out.pcMap then
        some out
      else none
    | none => none
  match tryMode (some vpSink) true true true false true true 256 true with
  | some out => some out
  | none =>
    match tryMode (some vpSink) true false true false true false 256 true with
    | some out => some out
    | none =>
      let vpNoSink := analyzeVirtCopyProp fns fn slice liveIn pcWeights false
      match tryMode (some vpNoSink) true false false false false false 256 true with
      | some out => some out
      | none =>
        match tryMode none false false false false false false 256 true with
        | some out => some out
        | none =>
          allocFnWithPlan fns fn slice liveIn wi gd none pcWeights
            false false false false false false 16

/-! ## 3. Whole-Program Validated Pass (`slotAlloc` & Certified Parallel `slotAllocPar`) -/

/-- Identity fallback candidate for a single function `fn` (preserves slots and code verbatim). -/
@[expose] public def identityAlloc (fn : FnInfo) (slice : Array Instr) : AllocOut :=
  let idRow := (Array.range fn.numSlots.toNat).map UInt16.ofNat
  ⟨fn.numSlots, Array.replicate slice.size idRow, slice, Array.range slice.size⟩

/-- Select and validate the per-function slot allocation candidate (falling back to
`identityAlloc` if the heuristic fails validation). -/
@[expose] public def chooseSlotFn (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr)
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
    | some (builds, _) => emitAllSlices P.fnNames builds 0 0 #[] #[]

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
    | some (builds, _) => emitAllSlices P.fnNames builds 0 0 #[] #[]

end LeanQbe.T.FastInterp.RB64
