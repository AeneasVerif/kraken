/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Core.Slot

/-!
# Shared Untrusted Graph-Coloring & Coalescing Heuristics (`FastInterp.SlotAllocHeuristics`)

A7-clean, M1-clean (`0` `FastInterp.Instr`/`CallBank`/`Fuse*`/`Pack64*` imports, `0` proof imports)
shared untrusted register-allocation, copy-coalescing, constant-propagation, and `movI`-sinking
heuristics parameterized over instruction type `I`, shared by `FastInterp.SlotAlloc` and
`FastInterp.RB64.SlotAlloc`.

All untrusted heuristic definitions are kept non-`@[expose]` in `public section` so public `.olean`
artifacts remain compact while preserving bit-for-bit identical output across both pipelines.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

-- Shared non-specialized loop combinators (zero `ForIn`/`StateT` bloat)

private def foldRangeN {α : Type} (rem i : Nat) (acc : α) (f : α → Nat → α) : α :=
  match rem with
  | 0 => acc
  | r + 1 => foldRangeN r (i + 1) (f acc i) f

private def findRangeN (rem i : Nat) (p : Nat → Bool) : Option Nat :=
  match rem with
  | 0 => none
  | r + 1 => if p i then some i else findRangeN r (i + 1) p

private def arrFoldN {α β : Type} (a : Array α) (rem i : Nat) (acc : β) (f : β → α → β) : β :=
  match rem with
  | 0 => acc
  | r + 1 => if h : i < a.size then arrFoldN a r (i + 1) (f acc a[i]) f else acc

private def arrAllN {α : Type} (a : Array α) (rem i : Nat) (p : α → Bool) : Bool :=
  match rem with
  | 0 => true
  | r + 1 => if h : i < a.size then if p a[i] then arrAllN a r (i + 1) p else false else true

private def arrFoldOptN {α β : Type} (a : Array α) (rem i : Nat) (acc : β)
    (f : β → α → Option β) : Option β :=
  match rem with
  | 0 => some acc
  | r + 1 =>
    if h : i < a.size then
      match f acc a[i] with
      | none => none
      | some acc' => arrFoldOptN a r (i + 1) acc' f
    else some acc

private def listFold {α β : Type} (xs : List α) (init : β) (f : β → α → β) : β :=
  match xs with
  | [] => init
  | x :: rest => listFold rest (f init x) f

private def foldWhileAux {α : Type} (step : α → Option α) : Nat → α → α
  | 0, acc => acc
  | rem + 1, acc =>
    match step acc with
    | none => acc
    | some acc' => foldWhileAux step rem acc'

private def foldRange {α : Type} (start stop : Nat) (init : α) (f : α → Nat → α) : α :=
  foldRangeN (stop - start) start init f

private def findRange (start stop : Nat) (p : Nat → Bool) : Option Nat :=
  findRangeN (stop - start) start p

private def arrFold {α β : Type} (a : Array α) (init : β) (f : β → α → β) : β :=
  arrFoldN a a.size 0 init f

private def arrAll {α : Type} (a : Array α) (p : α → Bool) : Bool :=
  arrAllN a a.size 0 p

private def arrFoldOpt {α β : Type} (a : Array α) (init : β) (f : β → α → Option β) : Option β :=
  arrFoldOptN a a.size 0 init f

private def containsNat (a : Array Nat) (x : Nat) : Bool :=
  !(arrAll a fun y => y != x)

private def containsU64 (a : Array UInt64) (x : UInt64) : Bool :=
  !(arrAll a fun y => y != x)

private def containsSlot (a : Array Slot) (x : Slot) : Bool :=
  !(arrAll a fun y => y != x)

private def pushUniqNat (a : Array Nat) (x : Nat) : Array Nat :=
  if containsNat a x then a else a.push x

private def optNatEq (o : Option Nat) (c : Nat) : Bool :=
  match o with | some v => v == c | none => false

private def optU64Eq (o : Option UInt64) (c : UInt64) : Bool :=
  match o with | some v => v == c | none => false

private def optSlotEq (o : Option Slot) (c : Slot) : Bool :=
  match o with | some v => v == c | none => false

private def arrFilter {α : Type} (a : Array α) (p : α → Bool) : Array α :=
  arrFold a #[] fun acc x => if p x then acc.push x else acc

private def findU64Idx? (a : Array UInt64) (x : UInt64) : Option Nat :=
  findRange 0 a.size fun i => if h : i < a.size then a[i] == x else false

/-- Candidate per-function slot-allocation result (before validation), parameterized by `I`. -/
public structure AllocOutGen (I : Type) where
  newNumSlots : UInt16
  cmap : Array (Array Slot)
  pre : Array I
  pcMap : Array Nat

public section

/-! ## 1. Union-Find, Interference Graph Primitives & Data Structures -/

/-- Total fuel-bounded Union-Find root lookup (read-only, `O(log N)` under union-by-size). -/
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
  if au.size ≤ av.size then containsNat au v else containsNat av u

/-- Add an undirected interference edge `(u, v)` (`u ≠ v`) if absent (in-place `RC = 1` push). -/
def addEdge (adj : Array (Array Nat)) (u v : Nat) : Array (Array Nat) :=
  if u == v || hasEdge adj u v then adj
  else
    let adj1 := adj.modify u (·.push v)
    adj1.modify v (·.push u)

/-- Push `v` onto `arr[u]` in-place (`RC = 1`) when `u < arr.size`. -/
def pushAt {α : Type} (arr : Array (Array α)) (u : Nat) (v : α) : Array (Array α) :=
  arr.modify u (·.push v)

/-- Check whether `v` lies in `[base, base + count)`. -/
private def heurInRange (base count v : Nat) : Bool :=
  base ≤ v && v < base + count

/-- Live-range web decomposition of `(slice, liveIn)`. -/
structure WebInfo where
  liveVars : Array (Array Nat)
  webAt : Array (Array Nat)
  numWebs : Nat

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

/-- Result of copy/`zext` coalescing over webs. -/
structure CoalResult where
  par : Array Nat
  preColor : Array (Option Nat)
  weight : Array Nat
  adj : Array (Array Nat)
  hints : Array (Array Nat)
  incHints : Array (Array Nat) := #[]
  hintWeights : Array (Array (Nat × Nat)) := #[]
  maxPcW : Array Nat := #[]

/-! ## 2. Pure Graph Coalescing (`coalesceWebsWith`) & Coloring (`colorUnitsWith`) -/

/-- Check conservative Briggs pressure guard against virtual slot limit `kLim`. -/
def briggsOk (adj : Array (Array Nat)) (par : Array Nat) (u v : Nat)
    (kLim : Nat := 256) : Bool :=
  let au := adj.getD u #[]
  let av := adj.getD v #[]
  if au.size + av.size < kLim then true
  else
    let hi1 := arrFold au 0 fun hi nb =>
      let r := ufFind par nb
      if r != u && r != v && (adj.getD r #[]).size ≥ kLim then hi + 1 else hi
    let hi2 := arrFold av hi1 fun hi nb =>
      let r := ufFind par nb
      if r != u && r != v && !(hasEdge adj u r) && (adj.getD r #[]).size ≥ kLim then hi + 1
      else hi
    hi2 < kLim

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
    Array Nat × Array Int × Array (Array (Nat × Int)) × Array (Option Nat) :=
  let (sp, so) := arrFold gd.slices (Array.range gd.numWebs, Array.replicate gd.numWebs (0 : Int))
    fun (sp, so) sl =>
      if sl.size ≥ 2 then
        let w0 := sl.getD 0 0
        foldRange 1 sl.size (sp, so) fun (sp, so) i =>
          let wi := sl.getD i 0
          let (r0, o0) := findSliceOffFuel sp.size sp so w0 0
          let (ri, oi) := findSliceOffFuel sp.size sp so wi 0
          let delta : Int := o0 + (i : Int) - oi
          if r0 != ri then (sp.setIfInBounds ri r0, so.setIfInBounds ri delta) else (sp, so)
      else (sp, so)
  let (wg, wo, mems) := foldRange 0 gd.numWebs
    (Array.replicate gd.numWebs 0, Array.replicate gd.numWebs (0 : Int),
      Array.replicate gd.numWebs (#[] : Array (Nat × Int)))
    fun (wg, wo, mems) w =>
      let (r, o) := findSliceOffFuel sp.size sp so w 0
      (wg.setIfInBounds w r, wo.setIfInBounds w o, mems.modify r (·.push (w, o)))
  let fixedC := foldRange 0 gd.numWebs gd.preColor fun fixedC gr =>
    let ms := mems.getD gr #[]
    if ms.size > 1 then
      let minO := arrFold ms (ms.getD 0 (0, 0)).2 fun m (_, o) => if o < m then o else m
      let fb := arrFold ms (none : Option Nat) fun fb (w, o) =>
        match gd.preColor.getD w none with
        | some pc =>
          let rel := o - minO
          if (pc : Int) ≥ rel then some ((pc : Int) - rel).toNat else fb
        | none => fb
      match fb with
      | some b =>
        arrFold ms fixedC fun fc (w, o) => fc.setIfInBounds w (some (b + (o - minO).toNat))
      | none => fixedC
    else fixedC
  (wg, wo, mems, fixedC)

/-- Plan a slice-consistent coalescing step between `ru` and `rv`, returning `some newFixed`
assignments on success or `none` if unsafe. -/
def planSliceCoalesce (p : Array Nat) (g : Array (Array Nat))
    (fixedC : Array (Option Nat)) (mu mv : Array (Nat × Int))
    (ru rv gu gv : Nat) (ou ov : Int) : Option (Array (Nat × Nat)) :=
  if gu == gv then
    match fixedC.getD ru none, fixedC.getD rv none with
    | some c1, some c2 => if c1 == c2 then some #[] else none
    | some c1, none =>
      if arrAll (g.getD rv #[]) (fun nb => !(optNatEq (fixedC.getD (ufFind p nb) none) c1)) then
        some #[(ru, c1), (rv, c1)]
      else none
    | none, some c2 =>
      if arrAll (g.getD ru #[]) (fun nb => !(optNatEq (fixedC.getD (ufFind p nb) none) c2)) then
        some #[(ru, c2), (rv, c2)]
      else none
    | none, none => some #[]
  else
    let delta : Int := ou - ov
    let (minO1, first1) := arrFold mu ((0 : Int), true) fun (m, fst) (_, o) =>
      if fst || o < m then (o, false) else (m, fst)
    let (minO, _) := arrFold mv (minO1, first1) fun (m, fst) (_, o) =>
      let o' := o + delta
      if fst || o' < m then (o', false) else (m, fst)
    let checkMems (arr : Array (Nat × Int)) (sh : Int) (fb0 : Option Nat) : Option Nat × Bool :=
      arrFold arr (fb0, true) fun (fb1, good) (w, o) =>
        let rw := ufFind p w
        match fixedC.getD rw none with
        | none => (fb1, good)
        | some fc =>
          let rel := (o + sh) - minO
          if (fc : Int) < rel then (fb1, false)
          else
            let b := ((fc : Int) - rel).toNat
            match fb1 with
            | none => (some b, good)
            | some b0 => (fb1, if b0 != b then false else good)
    let (fb1, ok1) := checkMems mu 0 none
    if !ok1 then none
    else
      let (fb2, ok2) := checkMems mv delta fb1
      if !ok2 then none
      else
        let noCrossInt := arrAll mu fun (w1, o1) =>
          let r1 := ufFind p w1
          arrAll mv fun (w2, o2) =>
            if o1 == o2 + delta then
              let r2 := ufFind p w2
              !(r1 != r2 && hasEdge g r1 r2)
            else true
        if !noCrossInt then none
        else match fb2 with
          | none => some #[]
          | some b =>
            let checkFixed (arr : Array (Nat × Int)) (sh : Int) (acc0 : Array (Nat × Nat)) :
                Option (Array (Nat × Nat)) :=
              arrFoldOpt arr acc0 fun acc (w, o) =>
                let rw := ufFind p w
                let cVal := b + ((o + sh) - minO).toNat
                if arrAll (g.getD rw #[])
                    (fun nb => !(optNatEq (fixedC.getD (ufFind p nb) none) cVal))
                then some (acc.push (rw, cVal))
                else none
            (checkFixed mu 0 #[]).bind fun fx1 => checkFixed mv delta fx1

/-- Merge two active union-find roots `a` and `b` using small-to-large adjacency merging. -/
def uniteWebRoots
    (st : Array Nat × Array (Option Nat) × Array Nat × Array (Array Nat) × Array (Option Nat))
    (a b : Nat) :
    Array Nat × Array (Option Nat) × Array Nat × Array (Array Nat) × Array (Option Nat) :=
  let (p_, pre_, wts_, g_, fc_) := st
  let ra := ufFind p_ a
  let rb := ufFind p_ b
  if ra == rb then st
  else
    let (keep, drop) :=
      if (g_.getD ra #[]).size ≥ (g_.getD rb #[]).size then (ra, rb) else (rb, ra)
    let p1 := p_.setIfInBounds drop keep
    let np := match pre_.getD keep none with | some x => some x | none => pre_.getD drop none
    let nf := match fc_.getD keep none with | some x => some x | none => fc_.getD drop none
    let g1 := arrFold (g_.getD drop #[]) g_ fun gAcc nb =>
      let rnb := ufFind p1 nb
      if rnb != keep then addEdge gAcc keep rnb else gAcc
    (p1, pre_.setIfInBounds keep np,
      wts_.setIfInBounds keep (wts_.getD keep 0 + wts_.getD drop 0),
      g1, fc_.setIfInBounds keep nf)

private def maxNbWt (p : Array Nat) (g : Array (Array Nat)) (wts : Array Nat) (w : Nat) : Nat :=
  arrFold (g.getD w #[]) 0 fun mx nb =>
    let nw := wts.getD (ufFind p nb) 0
    if nw > mx then nw else mx

private def maxNewNbWt (p : Array Nat) (g : Array (Array Nat)) (wts : Array Nat)
    (preW other : Nat) : Nat :=
  arrFold (g.getD other #[]) 0 fun mx nb =>
    let rnb := ufFind p nb
    if rnb != preW && !(hasEdge g preW rnb) then
      let nw := wts.getD rnb 0
      if nw > mx then nw else mx
    else mx

private def lowPinCheck (p : Array Nat) (g : Array (Array Nat)) (wts : Array Nat)
    (fixedC : Array (Option Nat)) (c : CopyCand) (ru rv : Nat)
    (newFixed : Array (Nat × Nat)) : Bool :=
  if c.isZext then true
  else arrAll newFixed fun (rw, cVal) =>
    if cVal < 8 && (fixedC.getD rw none).isNone then
      let r := ufFind p rw
      if r == ru && (fixedC.getD rv none).isSome then
        !(maxNewNbWt p g wts rv ru > 4 * max (wts.getD rv 0 + wts.getD ru 0) c.weight)
      else if r == rv && (fixedC.getD ru none).isSome then
        !(maxNewNbWt p g wts ru rv > 4 * max (wts.getD ru 0 + wts.getD rv 0) c.weight)
      else
        !(maxNbWt p g wts r > 4 * max (wts.getD r 0) c.weight)
    else true

private def coalesceStep (gd : GraphData) (allowMulti allowFixedSlice : Bool)
    (kLim : Nat)
    (cs : Array Nat × Array (Option Nat) × Array Nat × Array Nat × Array (Array Nat) ×
      Array (Array Nat) × Array (Array Nat) × Array (Array (Nat × Nat)) ×
      Array Nat × Array Int × Array (Array (Nat × Int)) × Array (Option Nat))
    (c : CopyCand) :
    Array Nat × Array (Option Nat) × Array Nat × Array Nat × Array (Array Nat) ×
      Array (Array Nat) × Array (Array Nat) × Array (Array (Nat × Nat)) ×
      Array Nat × Array Int × Array (Array (Nat × Int)) × Array (Option Nat) :=
  let (p, pre, wts, mpw, g, h, ih, hw, wGrp, wOff, gMems, fixedC) := cs
  let ru := ufFind p c.wd
  let rv := ufFind p c.wa
  if ru == rv then (p, pre, wts, mpw, g, h, ih, hw, wGrp, wOff, gMems, fixedC)
  else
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
      else if gu == gv then ou == ov else true
    let hasPre := (fixedC.getD ru none).isSome || (fixedC.getD rv none).isSome
    let fixedSliceOk := allowFixedSlice || !(hasPre && isMulti)
    let hotMultiOk := !isMulti || c.isZext || c.weight ≥ max (mpw.getD ru 0) (mpw.getD rv 0)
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
        if lowPinCheck p g wts fixedC c ru rv newFixed then some newFixed else none
    match plan? with
    | none =>
      if noInt then
        let h := pushAt (pushAt h ru rv) rv ru
        let hw := pushAt (pushAt hw ru (rv, c.weight)) rv (ru, c.weight)
        (p, pre, wts, mpw, g, h, ih, hw, wGrp, wOff, gMems, fixedC)
      else (p, pre, wts, mpw, g, h, ih, hw, wGrp, wOff, gMems, fixedC)
    | some newFixed =>
      let fixedC := arrFold newFixed fixedC fun fc (rw, cVal) => fc.setIfInBounds rw (some cVal)
      if gu == gv then
        let mpMerged := max (mpw.getD ru 0) (mpw.getD rv 0)
        let (p, pre, wts, g, fixedC) := uniteWebRoots (p, pre, wts, g, fixedC) ru rv
        let keepR := ufFind p ru
        let mpw := mpw.setIfInBounds keepR mpMerged
        let dropR := if keepR == ru then rv else ru
        let gMems := gMems.modify gu fun ms =>
          arrFilter ms fun x => ufFind p x.1 != dropR || x.1 == keepR
        (p, pre, wts, mpw, g, h, ih, hw, wGrp, wOff, gMems, fixedC)
      else
        let delta : Int := ou - ov
        let mp0 := max (mpw.getD ru 0) (mpw.getD rv 0)
        let st0 := uniteWebRoots (p, pre, wts, g, fixedC) ru rv
        let mpw0 := mpw.setIfInBounds (ufFind st0.1 ru) mp0
        let (st1, mpw1) := arrFold mu (st0, mpw0) fun acc (w1, o1) =>
          arrFold mv acc fun (st, mpw) (w2, o2) =>
            if o1 == o2 + delta then
              let r1 := ufFind st.1 w1
              let r2 := ufFind st.1 w2
              let mpPair := max (mpw.getD r1 0) (mpw.getD r2 0)
              let st' := uniteWebRoots st w1 w2
              (st', mpw.setIfInBounds (ufFind st'.1 w1) mpPair)
            else (st, mpw)
        let (p, pre, wts, g, fixedC) := st1
        let addMems (arr : Array (Nat × Int)) (sh : Int)
            (acc : Array (Nat × Int) × Array Nat × Array Nat × Array Int) :=
          arrFold arr acc fun (merged, seen, wGrp, wOff) (w, o) =>
            let rw := ufFind p w
            let o' := o + sh
            if containsNat seen rw then (merged, seen, wGrp, wOff)
            else
              (merged.push (rw, o'), seen.push rw,
                wGrp.setIfInBounds rw gu, wOff.setIfInBounds rw o')
        let (merged, _, wGrp, wOff) :=
          addMems mv delta (addMems mu 0 (#[], #[], wGrp, wOff))
        let gMems := (gMems.setIfInBounds gu merged).setIfInBounds gv #[]
        (p, pre, wts, mpw1, g, h, ih, hw, wGrp, wOff, gMems, fixedC)

/-- Greedily coalesce weighted copy pairs across the 256-slot file with slice-offset and
low-slot pinning guards. -/
def coalesceWebsWith (gd : GraphData) (allowMulti allowFixedSlice : Bool)
    (kLim : Nat) : CoalResult :=
  let (wGrp0, wOff0, mems0, fixed0) := initSliceGroups gd
  let sorted := gd.copies.qsort fun a b =>
    if a.weight != b.weight then a.weight > b.weight
    else if a.isZext != b.isZext then a.isZext
    else a.deadSrc && !b.deadSrc
  let st0 :=
    (Array.range gd.numWebs, gd.preColor, gd.webWeight,
      if gd.webMaxPcW.size == gd.numWebs then gd.webMaxPcW else gd.webWeight,
      gd.adj, Array.replicate gd.numWebs #[], Array.replicate gd.numWebs #[],
      Array.replicate gd.numWebs #[], wGrp0, wOff0, mems0, fixed0)
  let (p, pre, wts, mpw, g, h, ih, hw, _, _, _, _) :=
    arrFold sorted st0 (coalesceStep gd allowMulti allowFixedSlice kLim)
  let (h, ih) := arrFold gd.prefHints (h, ih) fun (h, ih) (u, v) =>
    let ru := ufFind p u
    let rv := ufFind p v
    if ru != rv && !(hasEdge g ru rv) then
      (pushAt (pushAt h ru rv) rv ru, pushAt (pushAt ih ru rv) rv ru)
    else (h, ih)
  let flatP := foldRange 0 gd.numWebs (Array.replicate gd.numWebs 0) fun fp w =>
    fp.setIfInBounds w (ufFind p w)
  let flatG := foldRange 0 gd.numWebs (Array.replicate gd.numWebs (#[] : Array Nat)) fun fg w =>
    if flatP.getD w w == w then
      let nbs := arrFold (g.getD w #[]) #[] fun acc nb =>
        let rnb := flatP.getD nb nb
        if rnb != w then pushUniqNat acc rnb else acc
      fg.setIfInBounds w nbs
    else fg
  ⟨flatP, pre, wts, flatG, h, ih, hw, mpw⟩

/-- Default full-register-file coalescing entry point. -/
def coalesceWebs (gd : GraphData) : CoalResult :=
  coalesceWebsWith gd true true 256

/-- A coloring unit: either a single coalesced web or a contiguous multi-slot slice group. -/
structure ColorUnit where
  members : Array (Nat × Nat)
  weight : Nat
  deg : Nat
  repId : Nat

/-- Group overlapping multi-slot slices into offset-consistent `ColorUnit`s. -/
def buildColorUnits (gd : GraphData) (cr : CoalResult) : Option (Array ColorUnit) :=
  let (gPar, gOff, ok) := arrFold gd.slices
    (Array.range gd.numWebs, Array.replicate gd.numWebs (0 : Int), true)
    fun (gp, goff, valid) sl =>
      if sl.size ≥ 2 then
        let w0 := ufFind cr.par (sl.getD 0 0)
        foldRange 1 sl.size (gp, goff, valid) fun (gp, goff, valid) i =>
          let wi := ufFind cr.par (sl.getD i 0)
          let (r0, o0) := findSliceOffFuel gp.size gp goff w0 0
          let (ri, oi) := findSliceOffFuel gp.size gp goff wi 0
          let delta : Int := o0 + (i : Int) - oi
          if r0 == ri then (gp, goff, if delta != 0 then false else valid)
          else (gp.setIfInBounds ri r0, goff.setIfInBounds ri delta, valid)
      else (gp, goff, valid)
  if !ok then none
  else
    let buckets := foldRange 0 gd.numWebs (Array.replicate gd.numWebs (#[] : Array (Nat × Int)))
      fun bkts w =>
        if cr.par.getD w w == w then
          let (r, o) := findSliceOffFuel gPar.size gPar gOff w 0
          pushAt bkts r (w, o)
        else bkts
    let units := foldRange 0 gd.numWebs (#[] : Array ColorUnit) fun us r =>
      let b := buckets.getD r #[]
      if b.size > 0 then
        let minOff := arrFold b (b.getD 0 (0, 0)).2 fun m (_, o) => if o < m then o else m
        let (mems, totW, totD) := arrFold b (Array.mkEmpty b.size, 0, 0)
          fun (ms, tw, td) (w, o) =>
            (ms.push (w, (o - minOff).toNat), tw + cr.weight.getD w 0,
              td + (cr.adj.getD w #[]).size)
        us.push ⟨mems, totW, totD, r⟩
      else us
    some units

/-- Check whether assigning `base + off` to every `(w, off) ∈ mems` avoids all colored neighbors. -/
def baseValid (cr : CoalResult) (colors : Array (Option Nat))
    (mems : Array (Nat × Nat)) (base : Nat) : Bool :=
  arrAll mems fun (w, off) =>
    let c := base + off
    arrAll (cr.adj.getD w #[]) fun rnb =>
      !(optNatEq (colors.getD rnb none) c)

private def collectHotConsts (units : Array ColorUnit) (unitConst : Array (Option UInt64))
    (useConstPool : Bool) : Array UInt64 :=
  if !useConstPool then #[]
  else
    let (vals, cnts, wts) := foldRange 0 units.size
      ((#[] : Array UInt64), (#[] : Array Nat), (#[] : Array Nat))
      fun (vals, cnts, wts) idx =>
        let u := units.getD idx ⟨#[], 0, 0, 0⟩
        if u.members.size == 1 then
          match unitConst.getD idx none with
          | none => (vals, cnts, wts)
          | some c =>
            match findU64Idx? vals c with
            | some k =>
              (vals, cnts.setIfInBounds k (cnts.getD k 0 + 1),
                wts.setIfInBounds k (wts.getD k 0 + u.weight))
            | none => (vals.push c, cnts.push 1, wts.push u.weight)
        else (vals, cnts, wts)
    let cands := foldRange 0 vals.size (#[] : Array (Nat × UInt64)) fun acc i =>
      if h : i < vals.size then
        if cnts.getD i 0 ≥ 2 then acc.push (wts.getD i 0, vals[i]) else acc
      else acc
    let sc := cands.qsort fun (w1, c1) (w2, c2) => if w1 != w2 then w1 > w2 else c1 < c2
    foldRange 0 (min 6 sc.size) #[] fun out i =>
      if h : i < sc.size then out.push sc[i].2 else out

private def mkForbAdjLoop (adj : Array Nat) (cs : Array (Option Nat)) (off : Nat) :
    Nat → Nat → UInt64 → Bool → UInt64 × Bool
  | 0, _, fm, hh => (fm, hh)
  | rem + 1, i, fm, hh =>
    if h : i < adj.size then
      match cs.getD adj[i] none with
      | none => mkForbAdjLoop adj cs off rem (i + 1) fm hh
      | some nc =>
        if nc ≥ off then
          let fb := nc - off
          if fb < 64 then
            mkForbAdjLoop adj cs off rem (i + 1) (fm ||| (1 <<< UInt64.ofNat fb)) hh
          else mkForbAdjLoop adj cs off rem (i + 1) fm true
        else mkForbAdjLoop adj cs off rem (i + 1) fm hh
    else (fm, hh)

private def mkForbMemsLoop (cr : CoalResult) (mems : Array (Nat × Nat))
    (cs : Array (Option Nat)) : Nat → Nat → UInt64 → Bool → UInt64 × Bool
  | 0, _, fm, hh => (fm, hh)
  | rem + 1, i, fm, hh =>
    if h : i < mems.size then
      let (w, off) := mems[i]
      let adjs := cr.adj.getD w #[]
      let (fm', hh') := mkForbAdjLoop adjs cs off adjs.size 0 fm hh
      mkForbMemsLoop cr mems cs rem (i + 1) fm' hh'
    else (fm, hh)

private def mkForbMasks (cr : CoalResult) (u : ColorUnit) (cs : Array (Option Nat)) :
    UInt64 × Bool :=
  mkForbMemsLoop cr u.members cs u.members.size 0 0 false

private def bestInPrefs (ps : Array Nat) (span maxEnd : Nat) (isValidB : Nat → Bool) :
    Option Nat :=
  arrFold ps none fun best b =>
    if b + span ≤ maxEnd && isValidB b then
      match best with
      | none => some b
      | some b0 => if b < b0 then some b else best
    else best

private def colorNonConstUnit (gd : GraphData) (cr : CoalResult) (preferHintsFirst : Bool)
    (u : ColorUnit) (colors : Array (Option Nat)) (usedNonConstMask : UInt64) :
    Array (Option Nat) × UInt64 × Bool :=
  let maxOff := arrFold u.members 0 fun m (_, off) => if off > m then off else m
  let span := maxOff + 1
  let uMaxPcW := arrFold u.members 0 fun m (w, _) => max m (cr.maxPcW.getD w 0)
  let (incPrefs, hotPrefs, coldPrefs, _) := arrFold u.members
    ((#[] : Array Nat), (#[] : Array Nat), (#[] : Array Nat), false)
    fun (incP, hotP, coldP, anyHW) (w, off) =>
      let incP := arrFold (cr.incHints.getD w #[]) incP fun acc hw =>
        match colors.getD (cr.par.getD hw hw) none with
        | some hc => if hc ≥ off then pushUniqNat acc (hc - off) else acc
        | none => acc
      let hws := cr.hintWeights.getD w #[]
      if !hws.isEmpty then
        let (hotP, coldP) := arrFold hws (hotP, coldP) fun (hp, cp) (hw, wt) =>
          match colors.getD (cr.par.getD hw hw) none with
          | some hc =>
            if hc ≥ off then
              let b := hc - off
              if wt ≥ uMaxPcW && wt * 8 ≥ u.weight then (pushUniqNat hp b, cp)
              else (hp, pushUniqNat cp b)
            else (hp, cp)
          | none => (hp, cp)
        (incP, hotP, coldP, true)
      else if !anyHW then
        let hotP := arrFold (cr.hints.getD w #[]) hotP fun acc hw =>
          match colors.getD (cr.par.getD hw hw) none with
          | some hc => if hc ≥ off then pushUniqNat acc (hc - off) else acc
          | none => acc
        (incP, hotP, coldP, false)
      else (incP, hotP, coldP, anyHW)
  let (forbMask, hasHigh) := mkForbMasks cr u colors
  let isValidB (b : Nat) : Bool :=
    if b < 64 then (forbMask &&& (1 <<< UInt64.ofNat b)) == 0
    else if !hasHigh then true
    else baseValid cr colors u.members b
  let lim := gd.numWebs + span + 16
  let bestIn (ps : Array Nat) (maxEnd : Nat) := bestInPrefs ps span maxEnd isValidB
  let findSpan (lo hi : Nat) := findRange lo hi fun b => b + span ≤ hi && isValidB b
  let pickBase : Option Nat :=
    (bestIn incPrefs 64)
    |>.orElse (fun () => if preferHintsFirst then bestIn hotPrefs 64 else none)
    |>.orElse (fun () => if preferHintsFirst then bestIn coldPrefs 64 else none)
    |>.orElse (fun () => bestIn hotPrefs 5)
    |>.orElse (fun () => bestIn coldPrefs 5)
    |>.orElse (fun () => bestIn hotPrefs 8)
    |>.orElse (fun () => findSpan 0 5)
    |>.orElse (fun () => bestIn hotPrefs 16)
    |>.orElse (fun () => bestIn coldPrefs 8)
    |>.orElse (fun () => findSpan 5 8)
    |>.orElse (fun () => bestIn coldPrefs 16)
    |>.orElse (fun () => findSpan 8 16)
    |>.orElse (fun () => bestIn hotPrefs 64)
    |>.orElse (fun () => bestIn coldPrefs 64)
    |>.orElse (fun () => findSpan 16 64)
    |>.orElse (fun () => bestIn hotPrefs lim)
    |>.orElse (fun () => bestIn coldPrefs lim)
    |>.orElse (fun () => findRange 0 lim isValidB)
  match pickBase with
  | none => (colors, usedNonConstMask, false)
  | some b =>
    let (colors, mask) := arrFold u.members (colors, usedNonConstMask) fun (cs, m) (w, off) =>
      let c := b + off
      (cs.setIfInBounds w (some c), if c < 64 then m ||| (1 <<< UInt64.ofNat c) else m)
    (colors, mask, true)

private def setUnitColorMems (mems : Array (Nat × Nat)) (b : Nat) :
    Nat → Nat → Array (Option Nat) → UInt64 → Array (Option Nat) × UInt64
  | 0, _, cs, m => (cs, m)
  | rem + 1, i, cs, m =>
    if h : i < mems.size then
      let (w, off) := mems[i]
      let c := b + off
      let m' := if c < 64 then m ||| (1 <<< UInt64.ofNat c) else m
      setUnitColorMems mems b rem (i + 1) (cs.setIfInBounds w (some c)) m'
    else (cs, m)

private def colorPreUnitsLoop (cr : CoalResult) (units : Array ColorUnit)
    (sortedIdx : Array Nat) : Nat → Nat → Array (Option Nat) → UInt64 → Bool →
    Array (Option Nat) × UInt64 × Bool
  | 0, _, cs, usedM, ok => (cs, usedM, ok)
  | rem + 1, i, cs, usedM, ok =>
    if h : i < sortedIdx.size then
      let u := units.getD sortedIdx[i] ⟨#[], 0, 0, 0⟩
      let (fixedBase, ok) := arrFold u.members ((none : Option Nat), ok) fun (fb, ok) (w, off) =>
        match cr.preColor.getD w none with
        | none => (fb, ok)
        | some p =>
          if p < off then (fb, false)
          else
            let b := p - off
            match fb with
            | none => (some b, ok)
            | some b0 => (fb, if b0 != b then false else ok)
      match fixedBase with
      | none => colorPreUnitsLoop cr units sortedIdx rem (i + 1) cs usedM ok
      | some b =>
        if !(baseValid cr cs u.members b) then
          colorPreUnitsLoop cr units sortedIdx rem (i + 1) cs usedM false
        else
          let (cs', usedM') := setUnitColorMems u.members b u.members.size 0 cs usedM
          colorPreUnitsLoop cr units sortedIdx rem (i + 1) cs' usedM' ok
    else (cs, usedM, ok)

private def colorNonConstLoop (gd : GraphData) (cr : CoalResult) (units : Array ColorUnit)
    (sortedIdx : Array Nat) (unitConst : Array (Option UInt64)) (hotConsts : Array UInt64)
    (useConstPool preferHintsFirst : Bool) : Nat → Nat → Array (Option Nat) → UInt64 → Bool →
    Array (Option Nat) × UInt64 × Bool
  | 0, _, cs, usedM, ok => (cs, usedM, ok)
  | rem + 1, i, cs, usedM, ok =>
    if h : i < sortedIdx.size then
      let ui := sortedIdx[i]
      let u := units.getD ui ⟨#[], 0, 0, 0⟩
      let firstW := (u.members.getD 0 (0, 0)).1
      let isHot :=
        if !useConstPool || hotConsts.isEmpty || u.members.size != 1 then false
        else match unitConst.getD ui none with
          | some c => containsU64 hotConsts c
          | none => false
      if (cs.getD firstW none).isNone && !isHot then
        let (cs', usedM', uOk) := colorNonConstUnit gd cr preferHintsFirst u cs usedM
        colorNonConstLoop gd cr units sortedIdx unitConst hotConsts useConstPool preferHintsFirst
          rem (i + 1) cs' usedM' (ok && uOk)
      else
        colorNonConstLoop gd cr units sortedIdx unitConst hotConsts useConstPool preferHintsFirst
          rem (i + 1) cs usedM ok
    else (cs, usedM, ok)

private def colorHotConstLoop (gd : GraphData) (cr : CoalResult) (units : Array ColorUnit)
    (sortedIdx : Array Nat) (unitConst : Array (Option UInt64)) (hotConsts : Array UInt64)
    (usedNonConstMask : UInt64) : Nat → Nat → Array (Option Nat) → Array (Option UInt64) →
    UInt64 → Bool → Array (Option Nat) × UInt64 × Bool
  | 0, _, cs, _, constMask, ok => (cs, constMask, ok)
  | rem + 1, i, cs, constSlot, constMask, ok =>
    if h : i < sortedIdx.size then
      let ui := sortedIdx[i]
      let u := units.getD ui ⟨#[], 0, 0, 0⟩
      let firstW := (u.members.getD 0 (0, 0)).1
      if u.members.size == 1 && (cs.getD firstW none).isNone then
        match unitConst.getD ui none with
        | none =>
          colorHotConstLoop gd cr units sortedIdx unitConst hotConsts usedNonConstMask
            rem (i + 1) cs constSlot constMask ok
        | some c =>
          if containsU64 hotConsts c then
            let (fm, hh) := mkForbMasks cr u cs
            let isV (b : Nat) : Bool :=
              if b < 64 then (fm &&& (1 <<< UInt64.ofNat b)) == 0
              else if !hh then true
              else baseValid cr cs u.members b
            let lim := max 64 (gd.numWebs + 16)
            let picked :=
              (findRange 0 64 fun b => optU64Eq (constSlot.getD b none) c && isV b)
              |>.orElse (fun () => findRange 0 64 fun b =>
                (constSlot.getD b none).isNone &&
                (usedNonConstMask &&& (1 <<< UInt64.ofNat b)) == 0 && isV b)
              |>.orElse (fun () => findRange 8 lim isV)
              |>.orElse (fun () => findRange 0 8 isV)
            match picked with
            | none =>
              colorHotConstLoop gd cr units sortedIdx unitConst hotConsts usedNonConstMask
                rem (i + 1) cs constSlot constMask false
            | some b =>
              let (constSlot', constMask') :=
                if b < 64 && (constSlot.getD b none).isNone &&
                    (usedNonConstMask &&& (1 <<< UInt64.ofNat b)) == 0 then
                  (constSlot.setIfInBounds b (some c), constMask ||| (1 <<< UInt64.ofNat b))
                else (constSlot, constMask)
              let cs' := arrFold u.members cs fun acc (w, off) =>
                acc.setIfInBounds w (some (b + off))
              colorHotConstLoop gd cr units sortedIdx unitConst hotConsts usedNonConstMask
                rem (i + 1) cs' constSlot' constMask' ok
          else
            colorHotConstLoop gd cr units sortedIdx unitConst hotConsts usedNonConstMask
              rem (i + 1) cs constSlot constMask ok
      else
        colorHotConstLoop gd cr units sortedIdx unitConst hotConsts usedNonConstMask
          rem (i + 1) cs constSlot constMask ok
    else (cs, constMask, ok)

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
  let hotConsts := collectHotConsts units unitConst useConstPool
  let (colors, usedNonConstMask, ok1) := colorPreUnitsLoop cr units sortedIdx sortedIdx.size 0
    (Array.replicate gd.numWebs none) 0 true
  if !ok1 then none
  else
    let (colors, usedNonConstMask, ok2) := colorNonConstLoop gd cr units sortedIdx unitConst
      hotConsts useConstPool preferHintsFirst sortedIdx.size 0 colors usedNonConstMask true
    let (colors, constMask, ok3) :=
      if useConstPool && hotConsts.size > 0 then
        colorHotConstLoop gd cr units sortedIdx unitConst hotConsts usedNonConstMask
          sortedIdx.size 0 colors (Array.replicate 64 none) 0 ok2
      else (colors, 0, ok2)
    if !ok3 then none
    else
      let out := foldRange 0 gd.numWebs (Array.replicate gd.numWebs 0) fun acc w =>
        let rw := cr.par.getD w w
        acc.setIfInBounds w ((colors.getD rw none).getD 0)
      some (out, constMask)

/-- Backwards-compatible wrapper for `colorUnitsWith`. -/
def colorUnits (gd : GraphData) (cr : CoalResult) (units : Array ColorUnit) :
    Option (Array Nat) :=
  (colorUnitsWith gd cr units #[] false false).map (·.1)

/-- Pick the smallest physical slot not appearing in `used` (up to `used.size + 1`). -/
def firstFreeColor (used : Array Nat) : Nat :=
  let rec loop (fuel c : Nat) : Nat :=
    match fuel with
    | 0 => c
    | f + 1 => if containsNat used c then loop f (c + 1) else c
  loop (used.size + 2) 0

/-! ## 3. Parameterized Web/Graph Builders, Constant Folding/Sinking & `allocFnGen` -/

/-- Virtual-level copy/constant folding decision for one instruction of type `I`. -/
inductive FoldKindGen (I : Type) where
  | keep
  | dead
  | skipBr
  | foldJmp (tgt : UInt32)
  | foldConst (imm : UInt64)
  | foldSpec (spec : I)
  deriving BEq, Inhabited

/-- Untrusted virtual-level reachability, constant-folding, and `movI` sinking plan. -/
structure VirtPlanGen (I : Type) where
  reach : Array Bool
  vConst : Array (Array (Option UInt64))
  foldKind : Array (FoldKindGen I)
  sinkStart : Array Bool
  matBefore : Array (Array (Nat × UInt64))

/-- Per-ISA instruction query and construction callbacks for `SlotAllocHeuristics`. -/
structure SlotHeuristicOps (I : Type) where
  trapIns : I
  instrTgt? : I → Option UInt32
  instrSuccs : Nat → Nat → Nat → I → List Nat
  isDefSlot : Array FnInfo → I → Nat → Bool
  instrDef0? : I → Option Slot
  instrDef1? : I → Option Slot
  instrUses : Array FnInfo → FnInfo → I → List Nat
  forEachUse : Array FnInfo → FnInfo → I → (Nat → Bool) → Bool
  callSliceInfo? : Array FnInfo → I → Option (Nat × Slot × Nat × Slot)
  isRet? : I → Option Slot
  isCopyZext? : I → Option (Slot × Slot × Bool)
  isIncjltPair? : I → Option (Slot × Slot)
  isAddI64? : I → Option (Slot × Slot × UInt64)
  isCmpAny : I → Bool
  isShlI2_64? : I → Option (Slot × Slot)
  isAddMOp : I → Bool
  isLd4OrSt4 : I → Bool
  isLd1OrSt1 : I → Bool
  isFuseSetupOp : I → Bool
  isFuseRootOp : I → Bool
  mkMovI : Slot → UInt64 → I
  isMovI? : I → Option (Slot × UInt64)
  mkJmp : UInt32 → I
  isJmp : I → Bool
  spGet : Array (Nat × UInt64) → Nat → Option UInt64
  nextOutVCSp : Array FnInfo → Array (Nat × UInt64) → I → Array (Nat × UInt64)
  meetVCSp : Array (Nat × UInt64) → Array (Nat × UInt64) → Array Bool →
    Array (Nat × UInt64) × Bool
  constBranchDir : (Slot → Option UInt64) → I → Option Bool
  evalConstInstr : (Slot → Option UInt64) → I → Option UInt64
  specializeInstr : Array I → Array Bool → Nat → (Slot → Option UInt64) → I → FoldKindGen I
  remapSlots : (Slot → Slot) → Slot → Slot → Slot → Slot → Slot → I → I
  slotReqOf : Array FnInfo → Nat → I → Nat
  copyPropCert3 : Array FnInfo → FnInfo → FnInfo → Array I → Array I →
    Array (Array Bool) → Array (Array Slot) → Array Nat →
    Array Bool × Array (Array (Option UInt64)) × Array (Array (Option Slot))
  checkFnSlotAlloc : Array FnInfo → FnInfo → UInt16 → Array I → Array (Array Bool) →
    Array (Array Slot) → Array I → Array Nat → Bool

/-- Estimate dynamic execution weight per local PC (`10 ^ min depth 6`) from backward jump
edges (collapsing multiple back-edges to the same loop header via `maxBack`). -/
def computePcWeightsGen {I : Type} (ops : SlotHeuristicOps I) (entry : Nat)
    (slice : Array I) : Array Nat :=
  let n := slice.size
  let maxBack := foldRange 0 n (Array.replicate n 0) fun mb k =>
    match ops.instrTgt? (slice.getD k ops.trapIns) with
    | some tgt =>
      if entry ≤ tgt.toNat then
        let t := tgt.toNat - entry
        if t ≤ k && t < n && k + 1 > mb.getD t 0 then mb.setIfInBounds t (k + 1) else mb
      else mb
    | none => mb
  let (dAdd, dSub) := foldRange 0 n (Array.replicate (n + 1) 0, Array.replicate (n + 1) 0)
    fun (a, s) t =>
      let e := maxBack.getD t 0
      if e > t && e ≤ n then
        (a.setIfInBounds t (a.getD t 0 + 1), s.setIfInBounds e (s.getD e 0 + 1))
      else (a, s)
  (foldRange 0 n (Array.replicate n 1, 0) fun (out, depth) k =>
    let depth' := depth + dAdd.getD k 0 - dSub.getD k 0
    (out.setIfInBounds k (10 ^ min depth' 6), depth')).1

/-- Partition live `(k, v)` pairs into connected live-range webs (`webAt[k][v] = 1 + w`,
`0` = dead). -/
def buildWebsGen {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo) (fn : FnInfo)
    (slice : Array I) (liveIn : Array (Array Bool)) : WebInfo :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let entry := fn.entry.toNat
  let (liveVars, nodeAt, numNodes) := foldRange 0 n
    (Array.mkEmpty n, Array.mkEmpty n, 0) fun (lvs, nAt, nextId) k =>
      let lrow := liveIn.getD k #[]
      let (lv, nrow, nextId) := foldRange 0 ns (#[], Array.replicate ns 0, nextId)
        fun (lv, nrow, nid) v =>
          if lrow.getD v false then
            (lv.push v, nrow.setIfInBounds v (nid + 1), nid + 1)
          else (lv, nrow, nid)
      (lvs.push lv, nAt.push nrow, nextId)
  let (par, _) := foldRange 0 n (Array.range numNodes, Array.replicate numNodes 1)
    fun acc k =>
      let ins := slice.getD k ops.trapIns
      let rowK := nodeAt.getD k #[]
      let incSlot? : Option Nat := (ops.isIncjltPair? ins).map (·.1.toNat)
      listFold (ops.instrSuccs entry n k ins) acc fun acc s =>
        if s < n then
          let rowS := nodeAt.getD s #[]
          arrFold (liveVars.getD s #[]) acc fun (p, sz) v =>
            if !(ops.isDefSlot fns ins v) || incSlot? == some v then
              let n1 := rowK.getD v 0
              let n2 := rowS.getD v 0
              if n1 > 0 && n2 > 0 then ufUnion p sz (n1 - 1) (n2 - 1) else (p, sz)
            else (p, sz)
        else acc
  let (rootToWeb, numWebs) := foldRange 0 numNodes (Array.replicate numNodes 0, 0)
    fun (r2w, cnt) i =>
      let r := ufFind par i
      if r2w.getD r 0 == 0 then (r2w.setIfInBounds r (cnt + 1), cnt + 1) else (r2w, cnt)
  let webAt := foldRange 0 n (Array.mkEmpty n) fun wAt k =>
    let rowK := nodeAt.getD k #[]
    let wrow := arrFold (liveVars.getD k #[]) (Array.replicate ns 0) fun wr v =>
      let nid := rowK.getD v 0
      if nid > 0 then wr.setIfInBounds v (rootToWeb.getD (ufFind par (nid - 1)) 0) else wr
    wAt.push wrow
  ⟨liveVars, webAt, numWebs⟩

private def collectContigSlice (wrow : Array Nat) (base count : Nat) : Option (Array Nat) :=
  let (arr, ok) := foldRange 0 count (Array.mkEmpty count, true) fun (arr, ok) i =>
    let w1 := wrow.getD (base + i) 0
    if w1 > 0 then (arr.push (w1 - 1), ok) else (arr, false)
  if ok then some arr else none

private def addDefInterf (g : Array (Array Nat)) (wrow : Array Nat) (lv : Array Nat)
    (wd1 : Nat) (skip : Nat → Bool) : Array (Array Nat) :=
  if wd1 == 0 then g
  else arrFold lv g fun g v =>
    if skip v then g
    else
      let wv1 := wrow.getD v 0
      if wv1 > 0 then addEdge g (wd1 - 1) (wv1 - 1) else g

private def buildGraphEdgesStep {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo)
    (slice : Array I) (liveIn : Array (Array Bool)) (wi : WebInfo) (pcWeights : Array Nat)
    (entry n : Nat) (acc : Array (Array Nat) × Array (Nat × Nat) × Array CopyCand) (k : Nat) :
    Array (Array Nat) × Array (Nat × Nat) × Array CopyCand :=
  let (g, ph, cps) := acc
  let ins := slice.getD k ops.trapIns
  let wrowK := wi.webAt.getD k #[]
  match ops.isCopyZext? ins with
  | some (d, a, isZ) =>
    if k + 1 < n then
      let wrowN := wi.webAt.getD (k + 1) #[]
      let wd1 := wrowN.getD d.toNat 0
      let wa1 := wrowK.getD a.toNat 0
      if wd1 > 0 && wa1 > 0 then
        let deadS := !((liveIn.getD (k + 1) #[]).getD a.toNat false)
        let cps := cps.push ⟨pcWeights.getD k 1, isZ, deadS, wd1 - 1, wa1 - 1⟩
        let g := addDefInterf g wrowN (wi.liveVars.getD (k + 1) #[]) wd1
          (fun v => v == d.toNat || v == a.toNat)
        (g, ph, cps)
      else (g, ph, cps)
    else (g, ph, cps)
  | none =>
    match ops.isIncjltPair? ins with
    | some (i, lim) =>
      let wi1 := wrowK.getD i.toNat 0
      let wl1 := wrowK.getD lim.toNat 0
      let g := if i != lim && wi1 > 0 && wl1 > 0 then addEdge g (wi1 - 1) (wl1 - 1) else g
      let g := if wi1 > 0 then
        listFold (ops.instrSuccs entry n k ins) g fun g s =>
          if s < n then addDefInterf g (wi.webAt.getD s #[]) (wi.liveVars.getD s #[]) wi1
            (fun v => v == i.toNat)
          else g
        else g
      (g, ph, cps)
    | none =>
      match ops.callSliceInfo? fns ins with
      | some (_, _, rc, retBase) =>
        if k + 1 < n then
          let wrowN := wi.webAt.getD (k + 1) #[]
          let lvN := wi.liveVars.getD (k + 1) #[]
          let g := foldRange 0 rc g fun g i =>
            addDefInterf g wrowN lvN (wrowN.getD (retBase.toNat + i) 0)
              (heurInRange retBase.toNat rc)
          (g, ph, cps)
        else (g, ph, cps)
      | none =>
        if k + 1 < n then
          let wrowN := wi.webAt.getD (k + 1) #[]
          let lvN := wi.liveVars.getD (k + 1) #[]
          let g := match ops.instrDef1? ins, ops.instrDef0? ins with
            | some d1, some d0 =>
              let w0 := wrowN.getD d0.toNat 0
              let w1 := wrowN.getD d1.toNat 0
              let g := if d0 != d1 && w0 > 0 && w1 > 0 then addEdge g (w0 - 1) (w1 - 1) else g
              let skip v := v == d0.toNat || v == d1.toNat
              addDefInterf (addDefInterf g wrowN lvN w0 skip) wrowN lvN w1 skip
            | none, some d0 =>
              addDefInterf g wrowN lvN (wrowN.getD d0.toNat 0) (fun v => v == d0.toNat)
            | _, _ => g
          match ops.isAddI64? ins with
          | some (u, i, imm) =>
            let wu1 := wrowN.getD u.toNat 0
            let wi1 := wrowK.getD i.toNat 0
            if ops.isCmpAny (slice.getD (k + 1) ops.trapIns) && imm == 1 then
              let ph := if wu1 > 0 && wi1 > 0 && wu1 != wi1 then
                ph.push (wu1 - 1, wi1 - 1) else ph
              (g, ph, cps)
            else
              let (k1, uSrc) := match ops.isCopyZext? (slice.getD (k + 1) ops.trapIns) with
                | some (u', a', _) => if a' == u && k + 2 < n then (k + 2, u') else (k + 1, u)
                | none => (k + 1, u)
              let ins1 := slice.getD k1 ops.trapIns
              let g := match ops.isShlI2_64? ins1 with
                | some (t, u') =>
                  if u' == uSrc && k1 + 2 < n &&
                      ops.isAddMOp (slice.getD (k1 + 1) ops.trapIns) &&
                      ops.isLd4OrSt4 (slice.getD (k1 + 2) ops.trapIns) then
                    let g := if wu1 > 0 && wi1 > 0 then addEdge g (wu1 - 1) (wi1 - 1) else g
                    let wt1 := (wi.webAt.getD (k1 + 1) #[]).getD t.toNat 0
                    if wt1 > 0 && wi1 > 0 then addEdge g (wt1 - 1) (wi1 - 1) else g
                  else g
                | none =>
                  if ops.isAddMOp ins1 && ops.isLd1OrSt1 (slice.getD (k1 + 1) ops.trapIns) &&
                      wu1 > 0 && wi1 > 0 then
                    addEdge g (wu1 - 1) (wi1 - 1)
                  else g
              (g, ph, cps)
          | none =>
            let g := match ops.isShlI2_64? ins with
              | some (t, i) =>
                if k + 2 < n && ops.isAddMOp (slice.getD (k + 1) ops.trapIns) &&
                    ops.isLd4OrSt4 (slice.getD (k + 2) ops.trapIns) then
                  let wt1 := wrowN.getD t.toNat 0
                  let wi1 := wrowK.getD i.toNat 0
                  if wt1 > 0 && wi1 > 0 then addEdge g (wt1 - 1) (wi1 - 1) else g
                else g
              | none => g
            (g, ph, cps)
        else (g, ph, cps)

/-- Construct the web interference graph, loop-weighted priorities, multi-slot slices, copy
candidates, and `Fuse` soft anti-hints. -/
def buildGraphGen {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo) (fn : FnInfo)
    (slice : Array I) (liveIn : Array (Array Bool)) (wi : WebInfo)
    (pcWeights : Array Nat) : GraphData :=
  let n := slice.size
  let entry := fn.entry.toNat
  let (numWebs, slices, retBaseW, extraEdges) := foldRange 0 n
    (wi.numWebs, (#[] : Array (Array Nat)), Array.replicate n (none : Option Nat),
      (#[] : Array (Nat × Nat)))
    fun (nw, sls, rbw, ex) k =>
      let ins := slice.getD k ops.trapIns
      let wrowK := wi.webAt.getD k #[]
      match ops.callSliceInfo? fns ins with
      | some (ar, argBase, rc, retBase) =>
        let sls := if ar ≥ 2 then
          match collectContigSlice wrowK argBase.toNat ar with
          | some arr => sls.push arr | none => sls
          else sls
        if rc ≥ 2 && k + 1 < n then
          let wrowN := wi.webAt.getD (k + 1) #[]
          let lvN := wi.liveVars.getD (k + 1) #[]
          let (nw, arr, ex) := foldRange 0 rc (nw, Array.mkEmpty rc, ex) fun (nw, arr, ex) i =>
            let w1 := wrowN.getD (retBase.toNat + i) 0
            if w1 > 0 then (nw, arr.push (w1 - 1), ex)
            else
              let dw := nw
              let ex := arrFold lvN ex fun ex v =>
                if !(heurInRange retBase.toNat rc v) then
                  let wv1 := wrowN.getD v 0
                  if wv1 > 0 then ex.push (dw, wv1 - 1) else ex
                else ex
              (nw + 1, arr.push dw, ex)
          (nw, sls.push arr, rbw.setIfInBounds k (arr[0]?), ex)
        else (nw, sls, rbw, ex)
      | none =>
        match ops.isRet? ins with
        | some resBase =>
          let rc := fn.retCount.toNat
          if rc ≥ 2 then
            match collectContigSlice wrowK resBase.toNat rc with
            | some arr => (nw, sls.push arr, rbw, ex)
            | none => (nw, sls, rbw, ex)
          else (nw, sls, rbw, ex)
        | none => (nw, sls, rbw, ex)
  let inMultiSlice := arrFold slices (Array.replicate numWebs false) fun ms sl =>
    arrFold sl ms fun ms w => ms.setIfInBounds w true
  let wrow0 := wi.webAt.getD 0 #[]
  let lv0 := wi.liveVars.getD 0 #[]
  let preColor := arrFold lv0 (Array.replicate numWebs (none : Option Nat)) fun pc v =>
    if v < fn.arity.toNat then
      let w1 := wrow0.getD v 0
      if w1 > 0 then pc.setIfInBounds (w1 - 1) (some v) else pc
    else pc
  let bump (acc : Array Nat × Array Nat) (w1 w : Nat) : Array Nat × Array Nat :=
    if w1 > 0 then
      let idx := w1 - 1
      (acc.1.setIfInBounds idx (acc.1.getD idx 0 + w),
        acc.2.setIfInBounds idx (max (acc.2.getD idx 0) w))
    else acc
  let (webWeight, webMaxPcW) := foldRange 0 n
    (Array.replicate numWebs 0, Array.replicate numWebs 0) fun acc k =>
      let ins := slice.getD k ops.trapIns
      let w := pcWeights.getD k 1
      let wrowK := wi.webAt.getD k #[]
      let acc := listFold (ops.instrUses fns fn ins) acc fun acc u => bump acc (wrowK.getD u 0) w
      if k + 1 < n then
        let wrowN := wi.webAt.getD (k + 1) #[]
        let acc := match ops.instrDef0? ins with
          | some d0 => bump acc (wrowN.getD d0.toNat 0) w | none => acc
        let acc := match ops.instrDef1? ins with
          | some d1 => bump acc (wrowN.getD d1.toNat 0) w | none => acc
        match ops.callSliceInfo? fns ins with
        | some (_, _, rc, retBase) =>
          foldRange 0 rc acc fun acc i => bump acc (wrowN.getD (retBase.toNat + i) 0) w
        | none => acc
      else acc
  let g0 := arrFold extraEdges (Array.replicate numWebs (#[] : Array Nat))
    fun g (u, v) => addEdge g u v
  let g1 := arrFold slices g0 fun g sl =>
    foldRange 0 sl.size g fun g i =>
      foldRange (i + 1) sl.size g fun g j => addEdge g (sl.getD i 0) (sl.getD j 0)
  let g2 := foldRange 0 lv0.size g1 fun g i =>
    let v1 := lv0.getD i 0
    if v1 < fn.arity.toNat then
      let w1 := wrow0.getD v1 0
      foldRange (i + 1) lv0.size g fun g j =>
        let v2 := lv0.getD j 0
        if v2 < fn.arity.toNat then
          let w2 := wrow0.getD v2 0
          if w1 > 0 && w2 > 0 then addEdge g (w1 - 1) (w2 - 1) else g
        else g
    else g
  let (adj, prefHints, copies) := foldRange 0 n (g2, #[], #[])
    (buildGraphEdgesStep ops fns slice liveIn wi pcWeights entry n)
  ⟨numWebs, preColor, webWeight, adj, prefHints, copies, slices, inMultiSlice, retBaseW, webMaxPcW⟩

/-- Check whether instruction `ins` specialized by `fk` still dynamically reads virtual slot `u`. -/
def virtReadsGen {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo) (fn : FnInfo)
    (ins : I) (fk : FoldKindGen I) (u : Nat) : Bool :=
  match fk with
  | .dead | .skipBr | .foldJmp _ | .foldConst _ => false
  | .foldSpec spec => !(ops.forEachUse fns fn spec (· != u))
  | .keep => !(ops.forEachUse fns fn ins (· != u))

/-- Step backward past un-targeted address-mode `Fuse` setup ops so materialized `.movI` prefixes
don't split superinstructions. -/
def adjustFuseRootSpGen {I : Type} (ops : SlotHeuristicOps I) (slice : Array I)
    (isJumpTgt : Array Bool) (vcSparse : Array (Array (Nat × UInt64)))
    (sd0 : Nat) (imm : UInt64) (m : Nat) : Nat :=
  let canBack (p : Nat) : Bool :=
    p > 0 && !(isJumpTgt.getD p false) &&
    optU64Eq (ops.spGet (vcSparse.getD (p - 1) #[]) sd0) imm &&
    ops.isFuseSetupOp (slice.getD (p - 1) ops.trapIns)
  if ops.isFuseRootOp (slice.getD m ops.trapIns) then
    let c1 := if canBack m then m - 1 else m
    let c2 := if canBack c1 then c1 - 1 else c1
    if canBack c2 then c2 - 1 else c2
  else m

private def trySinkConstAt {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo) (fn : FnInfo)
    (slice : Array I) (liveIn : Array (Array Bool)) (pcWeights : Array Nat)
    (isJumpTgt isLoopHdr : Array Bool) (inDeg : Array Nat) (reach : Array Bool)
    (vcSparse : Array (Array (Nat × UInt64))) (foldKind : Array (FoldKindGen I))
    (entry n k : Nat) (imm : UInt64) (sd0 : Slot)
    (ss : Array Bool) (mb : Array (Array (Nat × UInt64))) :
    Array Bool × Array (Array (Nat × UInt64)) :=
  let kw := pcWeights.getD k 1
  let st0 :=
    ((Array.replicate n false).setIfInBounds (k + 1) true, #[k + 1], 0, (#[] : Array Nat), true)
  let (_, _, _, matPCsF, okF) := foldWhileAux (fun (vis, q, qi, matPCs, ok) =>
    if !(qi < q.size && ok) then none
    else
      let m := q.getD qi 0
      let qi := qi + 1
      if !(reach.getD m false) || !((liveIn.getD m #[]).getD sd0.toNat false) then
        some (vis, q, qi, matPCs, ok)
      else if !(optU64Eq (ops.spGet (vcSparse.getD m #[]) sd0.toNat) imm) then
        some (vis, q, qi, matPCs, false)
      else if virtReadsGen ops fns fn (slice.getD m ops.trapIns)
          (foldKind.getD m .keep) sd0.toNat then
        let mr := adjustFuseRootSpGen ops slice isJumpTgt vcSparse sd0.toNat imm m
        if mr ≤ k || pcWeights.getD mr 1 > kw || isLoopHdr.getD mr false ||
            inDeg.getD mr 0 > 1 then
          some (vis, q, qi, matPCs, false)
        else
          some (vis, q, qi, pushUniqNat matPCs mr, ok)
      else if ops.isDefSlot fns (slice.getD m ops.trapIns) sd0.toNat then
        some (vis, q, qi, matPCs, ok)
      else
        let mins := slice.getD m ops.trapIns
        let succs : List Nat := match foldKind.getD m .keep with
          | .foldJmp tgt => [tgt.toNat - entry]
          | .skipBr => if m + 1 < n then [m + 1] else []
          | _ => ops.instrSuccs entry n m mins
        let (vis, q, matPCs, ok) := listFold succs (vis, q, matPCs, ok) fun (vis, q, mps, ok) s =>
          if s < n && reach.getD s false && (liveIn.getD s #[]).getD sd0.toNat false then
            let needMat := pcWeights.getD s 1 > kw || isLoopHdr.getD s false ||
              inDeg.getD s 0 > 1 || !(optU64Eq (ops.spGet (vcSparse.getD s #[]) sd0.toNat) imm)
            if needMat then
              let isJmpOnly := succs.length == 1 && match foldKind.getD m .keep with
                | .foldJmp _ => true
                | _ => ops.isJmp mins
              if isJmpOnly && m > k && pcWeights.getD m 1 ≤ kw &&
                  !(isLoopHdr.getD m false) && inDeg.getD m 0 ≤ 1 then
                (vis, q, pushUniqNat mps m, ok)
              else (vis, q, mps, false)
            else if !(vis.getD s false) then
              (vis.setIfInBounds s true, q.push s, mps, ok)
            else (vis, q, mps, ok)
          else (vis, q, mps, ok)
        some (vis, q, qi, matPCs, ok)) n st0
  if okF && !(containsNat matPCsF (k + 1)) then
    let matW := arrFold matPCsF 0 fun acc m => acc + pcWeights.getD m 1
    if matPCsF.size == 0 || (matPCsF.size == 1 && matW ≤ kw) || matW < kw then
      let ss := ss.setIfInBounds k true
      let mb := arrFold matPCsF mb fun mb m =>
        let cur := mb.getD m #[]
        if arrAll cur (fun (v, _) => v != sd0.toNat) then
          mb.setIfInBounds m (cur.push (sd0.toNat, imm))
        else mb
      (ss, mb)
    else (ss, mb)
  else (ss, mb)

/-- Compute `VirtPlanGen I` using sparse virtual constant rows. -/
def analyzeVirtCopyPropGen {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo)
    (fn : FnInfo) (slice : Array I) (liveIn : Array (Array Bool))
    (pcWeights : Array Nat) (allowSinking : Bool) : VirtPlanGen I :=
  let n := slice.size
  let entry := fn.entry.toNat
  let (isJumpTgt, isLoopHdr, inDeg) := foldRange 0 n
    (Array.replicate n false, Array.replicate n false, Array.replicate n 0)
    fun (jt, lh, idg) k =>
      let ins := slice.getD k ops.trapIns
      let idg := listFold (ops.instrSuccs entry n k ins) idg fun idg s =>
        if s < n then idg.setIfInBounds s (idg.getD s 0 + 1) else idg
      match ops.instrTgt? ins with
      | some tgt =>
        if entry ≤ tgt.toNat then
          let t := tgt.toNat - entry
          if t < n then
            (jt.setIfInBounds t true, if t ≤ k then lh.setIfInBounds t true else lh, idg)
          else (jt, lh, idg)
        else (jt, lh, idg)
      | none => (jt, lh, idg)
  let (reach, vcSparse) :=
    if n == 0 then (#[], #[])
    else
      let r0 := (Array.replicate n false).setIfInBounds 0 true
      let d0 := (Array.replicate n false).setIfInBounds 0 true
      let vc0 : Array (Array (Nat × UInt64)) := Array.replicate n #[]
      let (rF, _, vcF) := foldWhileAux (fun (r, dirty, vc) =>
        let (r, dirty, vc, anyD) :=
          foldRange 0 n (r, dirty, vc, false) fun (r, dirty, vc, anyD) k =>
          if r.getD k false && dirty.getD k false then
            let dirty := dirty.setIfInBounds k false
            let ins := slice.getD k ops.trapIns
            let row := vc.getD k #[]
            let vcf (s : Slot) := ops.spGet row s.toNat
            let outVC := ops.nextOutVCSp fns row ins
            let cDir := ops.constBranchDir vcf ins
            let ss :=
              if cDir == some true then
                match ops.instrTgt? ins with | some tgt => [tgt.toNat - entry] | none => []
              else if cDir == some false then
                if k + 1 < n then [k + 1] else []
              else ops.instrSuccs entry n k ins
            listFold ss (r, dirty, vc, anyD) fun (r, dirty, vc, anyD) s =>
              if s < n && s != 0 then
                let sLive := liveIn.getD s #[]
                if !(r.getD s false) then
                  (r.setIfInBounds s true, dirty.setIfInBounds s true,
                    vc.setIfInBounds s (arrFilter outVC fun (v, _) => sLive.getD v false), true)
                else
                  let cur := vc.getD s #[]
                  let vc := vc.setIfInBounds s #[]
                  let (mVC, c1) := ops.meetVCSp cur outVC sLive
                  let vc := vc.setIfInBounds s mVC
                  if c1 then (r, dirty.setIfInBounds s true, vc, true)
                  else (r, dirty, vc, anyD)
              else (r, dirty, vc, anyD)
          else (r, dirty, vc, anyD)
        if anyD then some (r, dirty, vc) else none) 64 (r0, d0, vc0)
      (rF, vcF)
  let foldKind := foldRange 0 n (Array.replicate n (FoldKindGen.keep : FoldKindGen I))
    fun fk k =>
      if !(reach.getD k false) then fk.setIfInBounds k .dead
      else
        let ins := slice.getD k ops.trapIns
        let vcf (s : Slot) := ops.spGet (vcSparse.getD k #[]) s.toNat
        match ops.constBranchDir vcf ins with
        | some false => fk.setIfInBounds k .skipBr
        | some true => fk.setIfInBounds k (.foldJmp ((ops.instrTgt? ins).getD 0))
        | none =>
          match ops.evalConstInstr vcf ins with
          | some imm => fk.setIfInBounds k (.foldConst imm)
          | none => fk.setIfInBounds k (ops.specializeInstr slice isJumpTgt k vcf ins)
  let (sinkStart, matBefore) :=
    if !allowSinking then (Array.replicate n false, Array.replicate n #[])
    else foldRange 0 n (Array.replicate n false, Array.replicate n (#[] : Array (Nat × UInt64)))
      fun (ss, mb) k =>
        match foldKind.getD k .keep with
        | .foldConst imm =>
          let ins := slice.getD k ops.trapIns
          match ops.instrDef0? ins with
          | some sd0 =>
            if k + 1 < n && (liveIn.getD (k + 1) #[]).getD sd0.toNat false then
              trySinkConstAt ops fns fn slice liveIn pcWeights isJumpTgt isLoopHdr inDeg
                reach vcSparse foldKind entry n k imm sd0 ss mb
            else (ss, mb)
          | none => (ss, mb)
        | _ => (ss, mb)
  ⟨reach, #[], foldKind, sinkStart, matBefore⟩

/-- Build `unitConst` annotations (`some c` if a unit's webs are purely defined by
`foldConst c`). -/
def computeUnitConstsGen {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo)
    (slice : Array I) (wi : WebInfo) (gd : GraphData) (cr : CoalResult)
    (units : Array ColorUnit) (vp : VirtPlanGen I) : Array (Option UInt64) :=
  let n := slice.size
  let numW := wi.numWebs
  let bad0 := foldRange 0 numW (Array.replicate numW false) fun bad w =>
    if (gd.preColor.getD w none).isSome || gd.inMultiSlice.getD w false then
      bad.setIfInBounds (cr.par.getD w w) true
    else bad
  let markBad (bad : Array Bool) (w1 : Nat) : Array Bool :=
    if w1 > 0 then bad.setIfInBounds (cr.par.getD (w1 - 1) (w1 - 1)) true else bad
  let (vals, bad) := foldRange 0 n (Array.replicate numW (none : Option UInt64), bad0)
    fun (vals, bad) k =>
      if k + 1 < n then
        let ins := slice.getD k ops.trapIns
        let wrowN := wi.webAt.getD (k + 1) #[]
        match ops.isIncjltPair? ins with
        | some (i, _) => (vals, markBad bad (wrowN.getD i.toNat 0))
        | none =>
          match ops.callSliceInfo? fns ins with
          | some (_, _, rc, retBase) =>
            (vals, foldRange 0 rc bad fun b i => markBad b (wrowN.getD (retBase.toNat + i) 0))
          | none =>
            let bad := match ops.instrDef1? ins with
              | some sd1 => markBad bad (wrowN.getD sd1.toNat 0) | none => bad
            match ops.instrDef0? ins with
            | none => (vals, bad)
            | some sd0 =>
              let w1 := wrowN.getD sd0.toNat 0
              if w1 > 0 then
                let rw := cr.par.getD (w1 - 1) (w1 - 1)
                match vp.foldKind.getD k .keep with
                | .foldConst imm =>
                  match vals.getD rw none with
                  | none => (vals.setIfInBounds rw (some imm), bad)
                  | some c0 => (vals, if c0 != imm then bad.setIfInBounds rw true else bad)
                | _ => (vals, bad.setIfInBounds rw true)
              else (vals, bad)
      else (vals, bad)
  let webConst := foldRange 0 numW vals fun vs w =>
    if bad.getD w false then vs.setIfInBounds w none else vs
  arrFold units (Array.mkEmpty units.size) fun acc u =>
    let v := if u.members.size == 1 then
      webConst.getD (u.members.getD 0 (0, 0)).1 none
      else none
    acc.push v

private def buildFlatChunks {I : Type} (n : Nat) (px : Array (Array I))
    (bd : Array (Option I)) (reach : Array Bool) : Array I × Array Nat :=
  foldRange 0 n (Array.mkEmpty n, Array.replicate n 0) fun (out, pm) k =>
    let off := if reach.getD k true then out.size else 0
    let pm := pm.setIfInBounds k off
    let out := arrFold (px.getD k #[]) out fun o p => o.push p
    let out := match bd.getD k none with | some ins' => out.push ins' | none => out
    (out, pm)

private def pushMaskBitsLoop (mask : UInt64) : Nat → Nat → Array Nat → Array Nat
  | 0, _, u => u
  | rem + 1, p, u =>
    let u' := if (mask &&& (1 <<< UInt64.ofNat p)) != 0 then u.push p else u
    pushMaskBitsLoop mask rem (p + 1) u'

private def remapInstrStepGen {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo)
    (fn : FnInfo) (slice : Array I) (liveIn : Array (Array Bool)) (wi : WebInfo) (gd : GraphData)
    (vp : VirtPlanGen I) (col : Array Nat) (constMask : UInt64) (cmap : Array (Array Slot))
    (useCopyProp : Bool) (n : Nat) (acc : Array (Array I) × Array (Option I)) (k : Nat) :
    Array (Array I) × Array (Option I) :=
  let (pfxChunks, bodyChunks) := acc
  let ins := slice.getD k ops.trapIns
  let row := cmap.getD k #[]
  let fk := if useCopyProp then vp.foldKind.getD k .keep else .keep
  let sinkIt := useCopyProp && vp.sinkStart.getD k false
  let deadSkip := match fk with
    | .dead | .skipBr => true
    | .foldConst _ =>
      k + 1 < n && (sinkIt ||
        match ops.instrDef0? ins with
        | some sd0 => !((liveIn.getD (k + 1) #[]).getD sd0.toNat false)
        | none => false)
    | _ =>
      match ops.isCopyZext? ins with
      | some (d, a, _) =>
        if k + 1 < n then
          !((liveIn.getD (k + 1) #[]).getD d.toNat false) ||
            (cmap.getD (k + 1) #[]).getD d.toNat 0 == row.getD a.toNat 0
        else false
      | none => false
  if deadSkip then (pfxChunks.push #[], bodyChunks.push none)
  else
    let pref := if useCopyProp then
      (arrFold (vp.matBefore.getD k #[]) ((#[] : Array I), (#[] : Array Slot))
        fun (pref, seenP) (v, imm) =>
          let pv := row.getD v 0
          if containsSlot seenP pv then (pref, seenP)
          else (pref.push (ops.mkMovI pv imm), seenP.push pv)).1
      else #[]
    let liveNextRow := if k + 1 < n then cmap.getD (k + 1) #[] else #[]
    let liveNextVars := if k + 1 < n then wi.liveVars.getD (k + 1) #[] else #[]
    let liveNextB := if k + 1 < n then liveIn.getD (k + 1) #[] else #[]
    let mkUsedThru : Unit → Array Nat := fun () =>
      let u0 := arrFold liveNextVars (Array.mkEmpty liveNextVars.size) fun u v =>
        if !(ops.isDefSlot fns ins v) then u.push (row.getD v 0).toNat else u
      if constMask != 0 then pushMaskBitsLoop constMask 64 0 u0 else u0
    let srcIns : I := match fk with
      | .foldConst imm => ops.mkMovI ((ops.instrDef0? ins).getD 0) imm
      | .foldJmp tgt => ops.mkJmp tgt
      | .foldSpec sp => sp
      | _ => ins
    let (d0, d1, argB, retB, resB) : Slot × Slot × Slot × Slot × Slot :=
      match ops.isIncjltPair? srcIns with
      | some (i, _) => (row.getD i.toNat 0, 0, 0, 0, 0)
      | none =>
        match ops.callSliceInfo? fns srcIns with
        | some (ar, argBase, rc, retBase) =>
          let argB := if ar == 0 then 0 else row.getD argBase.toNat 0
          let retB :=
            if rc == 0 then 0
            else if rc == 1 then
              if liveNextB.getD retBase.toNat false then liveNextRow.getD retBase.toNat 0
              else UInt16.ofNat (firstFreeColor (mkUsedThru ()))
            else match gd.retSliceBaseWeb.getD k none with
              | some w0 => UInt16.ofNat (col.getD w0 0)
              | none => 0
          (0, 0, argB, retB, 0)
        | none =>
          match ops.isRet? srcIns with
          | some resBase =>
            (0, 0, 0, 0, if fn.retCount.toNat == 0 then 0 else row.getD resBase.toNat 0)
          | none =>
            match ops.instrDef1? srcIns, ops.instrDef0? srcIns with
            | some sd1, some sd0 =>
              let l0 := liveNextB.getD sd0.toNat false
              let l1 := liveNextB.getD sd1.toNat false
              if sd0 == sd1 then
                let c := if l1 then liveNextRow.getD sd1.toNat 0
                  else UInt16.ofNat (firstFreeColor (mkUsedThru ()))
                (c, c, 0, 0, 0)
              else
                let usedThru := if l0 && l1 then #[] else mkUsedThru ()
                let c0 := if l0 then (liveNextRow.getD sd0.toNat 0).toNat
                  else
                    let excl := if l1 then usedThru.push (liveNextRow.getD sd1.toNat 0).toNat
                      else usedThru
                    firstFreeColor excl
                let c1 := if l1 then (liveNextRow.getD sd1.toNat 0).toNat
                  else firstFreeColor (usedThru.push c0)
                (UInt16.ofNat c0, UInt16.ofNat c1, 0, 0, 0)
            | none, some sd0 =>
              let d0 := if liveNextB.getD sd0.toNat false then liveNextRow.getD sd0.toNat 0
                else UInt16.ofNat (firstFreeColor (mkUsedThru ()))
              (d0, 0, 0, 0, 0)
            | _, _ => (0, 0, 0, 0, 0)
    let ins' := ops.remapSlots (fun s => row.getD s.toNat 0) d0 d1 argB retB resB srcIns
    (pfxChunks.push pref, bodyChunks.push (some ins'))

private def pruneCopyPropChunksGen {I : Type} (ops : SlotHeuristicOps I) (slice : Array I)
    (liveIn : Array (Array Bool)) (cmap : Array (Array Slot)) (n : Nat)
    (cReach : Array Bool) (cPConst : Array (Array (Option UInt64)))
    (cPEq : Array (Array (Option Slot))) (pfxChunks : Array (Array I))
    (bodyChunks : Array (Option I)) : Array (Array I) × Array (Option I) :=
  foldRange 0 n (pfxChunks, bodyChunks) fun (pfx1, bd1) k =>
    if !(cReach.getD k false) then (pfx1, bd1)
    else
      let pc := cPConst.getD k #[]
      let pe := cPEq.getD k #[]
      let curP := pfx1.getD k #[]
      let pfx1 := if curP.size > 0 then
        let (filtered, _) := arrFold curP (Array.mkEmpty curP.size, pc) fun (fl, pcCur) p =>
          match ops.isMovI? p with
          | some (d0, imm) =>
            if !(optU64Eq (pcCur.getD d0.toNat none) imm) then
              (fl.push p, pcCur.setIfInBounds d0.toNat (some imm))
            else (fl, pcCur)
          | none => (fl.push p, pcCur)
        pfx1.setIfInBounds k filtered
        else pfx1
      let bd1 := if (pfx1.getD k #[]).size == 0 && k + 1 < n then
        match bd1.getD k none with
        | none => bd1
        | some ins' =>
          let origIns := slice.getD k ops.trapIns
          let nextLive := liveIn.getD (k + 1) #[]
          let nextRow := cmap.getD (k + 1) #[]
          match ops.isMovI? ins' with
          | some (d0, imm) =>
            if optU64Eq (pc.getD d0.toNat none) imm then
              let dropOk := match ops.instrDef0? origIns with
                | some sd0 =>
                  !(nextLive.getD sd0.toNat false) || nextRow.getD sd0.toNat 0 == d0
                | none => false
              if dropOk then bd1.setIfInBounds k none else bd1
            else bd1
          | none =>
            match ops.isCopyZext? ins' with
            | some (d0, ca, _) =>
              if d0 == ca || optSlotEq (pe.getD d0.toNat none) ca ||
                  optSlotEq (pe.getD ca.toNat none) d0 then
                let dropOk := match ops.isCopyZext? origIns with
                  | some (d, _, _) =>
                    !(nextLive.getD d.toNat false) || nextRow.getD d.toNat 0 == d0
                  | none => false
                if dropOk then bd1.setIfInBounds k none else bd1
              else bd1
            | none => bd1
        else bd1
      (pfx1, bd1)

/-- Inner parameterized slot allocator taking an optional precomputed `VirtPlanGen I`. -/
def allocFnWithPlanGen {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo) (fn : FnInfo)
    (slice : Array I) (liveIn : Array (Array Bool)) (wi : WebInfo) (gd : GraphData)
    (vp? : Option (VirtPlanGen I)) (pcWeights : Array Nat)
    (useCopyProp useConstPool allowSinking preferHintsFirst : Bool)
    (allowMulti allowFixedSlice : Bool) (kLim : Nat) : Option (AllocOutGen I) :=
  let n := slice.size
  let ns := fn.numSlots.toNat
  let vp : VirtPlanGen I :=
    if !useCopyProp then ⟨#[], #[], #[], #[], #[]⟩
    else match vp? with
      | some p => p
      | none =>
        let pw :=
          if pcWeights.size == n then pcWeights else computePcWeightsGen ops fn.entry.toNat slice
        analyzeVirtCopyPropGen ops fns fn slice liveIn pw allowSinking
  let cr := coalesceWebsWith gd allowMulti allowFixedSlice kLim
  match buildColorUnits gd cr with
  | none => none
  | some units =>
    let uConsts := if useCopyProp && useConstPool then
      computeUnitConstsGen ops fns slice wi gd cr units vp else #[]
    match colorUnitsWith gd cr units uConsts useConstPool preferHintsFirst with
    | none => none
    | some (col, constMask) =>
      let cmap := foldRange 0 n (Array.mkEmpty n) fun cm k =>
        let wrow := wi.webAt.getD k #[]
        let crow := arrFold (wi.liveVars.getD k #[]) (Array.replicate ns (0 : Slot)) fun cr v =>
          let w1 := wrow.getD v 0
          if w1 > 0 then cr.setIfInBounds v (UInt16.ofNat (col.getD (w1 - 1) 0)) else cr
        cm.push crow
      let (pfxChunks, bodyChunks) := foldRange 0 n (Array.mkEmpty n, Array.mkEmpty n)
        (remapInstrStepGen ops fns fn slice liveIn wi gd vp col constMask cmap useCopyProp n)
      let (out0, pm0) := buildFlatChunks n pfxChunks bodyChunks
        (if useCopyProp then vp.reach else Array.replicate n true)
      let (pre, pcMap) :=
        if !useCopyProp || out0.size == 0 then (out0, pm0)
        else
          let maxR0 := max (arrFold out0 fn.arity.toNat fun mx ins' =>
            max mx (ops.slotReqOf fns fn.retCount.toNat ins')) 1
          let fn'0 : FnInfo := { fn with numSlots := UInt16.ofNat maxR0 }
          let (cReach, cPConst, cPEq) :=
            ops.copyPropCert3 fns fn fn'0 slice out0 liveIn cmap pm0
          let (pfx1, bd1) :=
            pruneCopyPropChunksGen ops slice liveIn cmap n cReach cPConst cPEq pfxChunks bodyChunks
          buildFlatChunks n pfx1 bd1 cReach
      let mx1 := foldRange 0 n fn.arity.toNat fun mx k =>
        let crow := cmap.getD k #[]
        arrFold (wi.liveVars.getD k #[]) mx fun mx v => max mx ((crow.getD v 0).toNat + 1)
      let maxReq := arrFold pre mx1 fun mx ins' =>
        max mx (ops.slotReqOf fns fn.retCount.toNat ins')
      if maxReq < 65536 then some ⟨UInt16.ofNat maxReq, cmap, pre, pcMap⟩ else none

/-- Untrusted per-function slot allocator cascading conservatively on validation fallback. -/
def allocFnGen {I : Type} (ops : SlotHeuristicOps I) (fns : Array FnInfo) (fn : FnInfo)
    (slice : Array I) (liveIn : Array (Array Bool)) : Option (AllocOutGen I) :=
  let pcWeights := computePcWeightsGen ops fn.entry.toNat slice
  let wi := buildWebsGen ops fns fn slice liveIn
  let gd := buildGraphGen ops fns fn slice liveIn wi pcWeights
  let vpSink := analyzeVirtCopyPropGen ops fns fn slice liveIn pcWeights true
  let tryMode (vp? : Option (VirtPlanGen I)) (ucp ucpool sink phf am af : Bool)
      (kLim : Nat) (needPack : Bool) : Option (AllocOutGen I) :=
    match allocFnWithPlanGen ops fns fn slice liveIn wi gd vp? pcWeights
        ucp ucpool sink phf am af kLim with
    | some out =>
      if (!needPack || out.newNumSlots.toNat < 256) &&
          ops.checkFnSlotAlloc fns fn out.newNumSlots slice liveIn out.cmap out.pre out.pcMap then
        some out
      else none
    | none => none
  (tryMode (some vpSink) true true true false true true 256 true)
  |>.orElse (fun () => tryMode (some vpSink) true false true false true false 256 true)
  |>.orElse (fun () =>
    let vpNoSink := analyzeVirtCopyPropGen ops fns fn slice liveIn pcWeights false
    tryMode (some vpNoSink) true false false false false false 256 true)
  |>.orElse (fun () => tryMode none false false false false false false 256 true)
  |>.orElse (fun () =>
    allocFnWithPlanGen ops fns fn slice liveIn wi gd none pcWeights
      false false false false false false 16)

end

end LeanQbe.T.FastInterp
