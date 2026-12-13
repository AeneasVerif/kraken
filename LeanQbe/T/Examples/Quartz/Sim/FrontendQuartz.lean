/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Backend.Flatten
public import LeanQbe.T.Examples.Quartz.Backend.FlattenLemmas
public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.Sim.SimIR
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Native Quartz & Modular `W2AG` Frontends for `QuartzSim` (`Quartz.Sim.FrontendQuartz`)

Connects `Quartz` hardware specifications (`QSeqModule` and `ModWordPkg`) directly to
`Quartz.Sim.SimModule` (`<= std3`, `0` `sorry`, `0` warnings):
1. **Verified `QSeqModule → SimModule` Lowering (`simOfQSeq`):**
   Composes `Flatten.flattenQSeq` with `SimModule.ofWordModule` and proves `#assert_std3`
   preservation of well-formedness (`simOfQSeq_checkWf`), single-step execution
   (`simOfQSeq_stepMask`), and multi-cycle state/output traces (`simOfQSeq_stateAt`,
   `simOfQSeq_outAt`).
2. **Hierarchical `QType` Leaf Reflection (`QFieldSlice`, `collectQTypeLeaves`):**
   Extracts exact `(name, bitOffset, width)` slices matching `QType.pack` (`pair`, `struct`,
   `array`, `either`, `bits`) for CXXRTL-style signal reflection (`qz_signal_desc_t[]`).
3. **Modular `ModWordPkg → SimModule` Lowering (`ModSimCfg`, `simOfModWordPkg`):**
   Inlines acyclic `ModWordPkg` call graphs (such as `TV0Bio-Harvard`'s 11-module `W2AG` package)
   in a single linear pass, slicing packed inputs, split-bank ICG + async-reset registers
   (`clk` AON + `gclk` gated `[gatedLo, gatedHi)`, non-zero `fullResetMask`), and named outputs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Sim

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend

@[expose] public section

/-! ## 1. Verified `QSeqModule → SimModule` Lowering -/

/-- Lower any `QSeqModule In State Out` into a single-domain `SimModule` via `flattenQSeq`. -/
def simOfQSeq {In State Out : QType} (m : QSeqModule In State Out) :
    SimModule [In.size] [State.size] [Out.size] :=
  SimModule.ofWordModule m.name (flattenQSeq m)

/-! ## 2. Hierarchical `QType` Field Slice Extraction (Matching `QType.pack`) -/

/-- Named bit-slice `[offset, offset + width)` inside a packed `QType`. -/
structure QFieldSlice where
  name   : String
  offset : Nat
  width  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Replicate `collectArrayElem` across `0 .. n - 1` without mutual recursion. -/
def expandArrayLeaves (elemSlices : Nat → Nat → List QFieldSlice)
    (baseOff elemSz idx : Nat) : Nat → List QFieldSlice
  | 0 => []
  | rem + 1 =>
    elemSlices idx baseOff ++
      expandArrayLeaves elemSlices (baseOff + elemSz) elemSz (idx + 1) rem

mutual
  /-- Extract LSB-ordered leaf field slices of `t` starting at bit `baseOff` under `prefixName`. -/
  def collectQTypeLeavesAux : QType → String → Nat → List QFieldSlice
    | .bits 0, _, _ => []
    | .bits w, prefixName, baseOff =>
      let nm := if prefixName.isEmpty then "val" else prefixName
      [{ name := nm, offset := baseOff, width := w }]
    | .pair a b, prefixName, baseOff =>
      let pfxFst := if prefixName.isEmpty then "fst" else prefixName ++ "_fst"
      let pfxSnd := if prefixName.isEmpty then "snd" else prefixName ++ "_snd"
      collectQTypeLeavesAux b pfxSnd baseOff ++
        collectQTypeLeavesAux a pfxFst (baseOff + b.size)
    | .either a b, prefixName, baseOff =>
      let payW := Nat.max a.size b.size
      let tagNm := if prefixName.isEmpty then "tag" else prefixName ++ "_tag"
      let payNm := if prefixName.isEmpty then "payload" else prefixName ++ "_payload"
      let paySlice :=
        if payW == 0 then [] else [{ name := payNm, offset := baseOff, width := payW }]
      paySlice ++ [{ name := tagNm, offset := baseOff + payW, width := 1 }]
    | .struct _ fs, prefixName, baseOff =>
      collectStructLeavesAux fs prefixName baseOff
    | .array elemTy n, prefixName, baseOff =>
      expandArrayLeaves
        (fun idx off =>
          let subPfx := if prefixName.isEmpty then s!"elem_{idx}" else s!"{prefixName}_{idx}"
          collectQTypeLeavesAux elemTy subPfx off)
        baseOff elemTy.size 0 n

  /-- Helper for `QType.struct`: tail fields sit at lower bit offsets, head field at high bits. -/
  def collectStructLeavesAux : List (String × QType) → String → Nat → List QFieldSlice
    | [], _, _ => []
    | (fnm, fty) :: rest, prefixName, baseOff =>
      let subPfx := if prefixName.isEmpty then fnm else prefixName ++ "_" ++ fnm
      let tailW := QType.sizeStruct rest
      collectStructLeavesAux rest prefixName baseOff ++
        collectQTypeLeavesAux fty subPfx (baseOff + tailW)
end

/-- Extract all positive-width leaf bit-slices of `t` in ascending LSB order. -/
def collectQTypeLeaves (t : QType) (prefixName : String := "") : Array QFieldSlice :=
  (collectQTypeLeavesAux t prefixName 0).toArray

/-- Partition a contiguous `[lo, hi)` bit range into `<= maxChunkW`-bit slices (e.g. `64b`)
whenever a single slice exceeds `maxChunkW`, keeping every emitted register native `_BitInt`. -/
def chunkFieldSlices (slices : Array QFieldSlice) (maxChunkW : Nat := 64) : Array QFieldSlice :=
  Id.run do
    let cap := Nat.max 1 maxChunkW
    let mut out : Array QFieldSlice := #[]
    for sl in slices do
      if sl.width == 0 then
        pure ()
      else if sl.width <= cap then
        out := out.push sl
      else
        let mut pos := 0
        let mut part := 0
        while pos < sl.width do
          let w := Nat.min cap (sl.width - pos)
          out := out.push {
            name := s!"{sl.name}_w{part}",
            offset := sl.offset + pos,
            width := w
          }
          pos := pos + w
          part := part + 1
    return out

/-! ## 3. Acyclic `ModWordPkg` Inliner & Split-Bank ICG / Async-Reset `SimModule` Builder -/

/-- Split-bank ICG & async-reset configuration for lowering a `ModWordPkg` sequential root
(`step_in = {state_q[stateW-1:0], in_packed[inW-1:0]}`,
 `step_out = {state_next[stateW-1:0], out_packed[outW-1:0]}`). -/
structure ModSimCfg where
  name         : String
  inW          : Nat
  stateW       : Nat
  outW         : Nat
  inSlices     : Array QFieldSlice
  stateSlices  : Array QFieldSlice
  outSlices    : Array QFieldSlice
  /-- Optional `(gatedLo, gatedHi, clkEnOutBit)` for split-bank ICG (`domain 1 = gclk`). -/
  icg?         : Option (Nat × Nat × Nat) := none
  /-- Optional `(rstInBit, activeLow, fullResetMask)` for async reset across `state_q`. -/
  asyncReset?  : Option (Nat × Bool × Nat) := none
  deriving DecidableEq, Repr

/-- Inline `pkg.fns[fnIdx]` on `argSlot` by appending `WordOp`s onto `stmts`
(`baseSlot` = number of primary input + register slots). -/
def inlineModFnAux (pkg : ModWordPkg) :
    (fuel : Nat) → (fnIdx : Nat) → (argSlot : Nat) → (baseSlot : Nat) →
    Array WordOp → Array WordOp × Nat
  | 0, _, argSlot, _, stmts => (stmts, argSlot)
  | fuel + 1, fnIdx, argSlot, baseSlot, stmts0 =>
    Id.run do
      let f := pkg.fns.getD fnIdx default
      let mut stmts := stmts0
      let mut slotMap : Array Nat := #[argSlot]
      let remap (s : Nat) (sm : Array Nat) : Nat := sm.getD s 0
      for mop in f.stmts do
        match mop with
        | .prim op =>
          let op' : WordOp :=
            match op with
            | .const w v => .const w v
            | .not w a => .not w (remap a slotMap)
            | .and w a b => .and w (remap a slotMap) (remap b slotMap)
            | .or w a b => .or w (remap a slotMap) (remap b slotMap)
            | .xor w a b => .xor w (remap a slotMap) (remap b slotMap)
            | .add w a b => .add w (remap a slotMap) (remap b slotMap)
            | .sub w a b => .sub w (remap a slotMap) (remap b slotMap)
            | .mul w a b => .mul w (remap a slotMap) (remap b slotMap)
            | .shl w nw a s => .shl w nw (remap a slotMap) (remap s slotMap)
            | .lshr w nw a s => .lshr w nw (remap a slotMap) (remap s slotMap)
            | .ashr w nw a s => .ashr w nw (remap a slotMap) (remap s slotMap)
            | .eq w a b => .eq w (remap a slotMap) (remap b slotMap)
            | .ult w a b => .ult w (remap a slotMap) (remap b slotMap)
            | .slt w a b => .slt w (remap a slotMap) (remap b slotMap)
            | .extract aw lo len a => .extract aw lo len (remap a slotMap)
            | .concat w1 w2 hi lo => .concat w1 w2 (remap hi slotMap) (remap lo slotMap)
            | .zext aw w' a => .zext aw w' (remap a slotMap)
            | .sext aw w' a => .sext aw w' (remap a slotMap)
            | .rep ew n a => .rep ew n (remap a slotMap)
            | .ite w c t fl => .ite w (remap c slotMap) (remap t slotMap) (remap fl slotMap)
          let newSlot := baseSlot + stmts.size
          stmts := stmts.push op'
          slotMap := slotMap.push newSlot
        | .call calleeIdx _ _ cArg =>
          let mappedArg := remap cArg slotMap
          let (stmts', calOut) := inlineModFnAux pkg fuel calleeIdx mappedArg baseSlot stmts
          stmts := stmts'
          slotMap := slotMap.push calOut
      return (stmts, remap f.outSlot slotMap)

/-- Concatenate an array of `(slot, width)` pairs expressed in ascending LSB order into one
packed `totalW`-bit slot (`hi ++ lo`). -/
def emitConcatLsbSlots (baseSlot : Nat) (stmts0 : Array WordOp)
    (lsbSlots : Array (Nat × Nat)) : Array WordOp × Nat :=
  Id.run do
    let mut stmts := stmts0
    if lsbSlots.isEmpty then
      let s := baseSlot + stmts.size
      stmts := stmts.push (.const 0 0#0)
      return (stmts, s)
    let (s0, w0) := lsbSlots[0]!
    let mut accSlot := s0
    let mut accW := w0
    for i in [1:lsbSlots.size] do
      let (hiSlot, hiW) := lsbSlots[i]!
      let nxtSlot := baseSlot + stmts.size
      stmts := stmts.push (.concat hiW accW hiSlot accSlot)
      accSlot := nxtSlot
      accW := accW + hiW
    return (stmts, accSlot)

/-- Remap operand slot references inside a `WordOp` using `f`. -/
def mapWordOpSlots (f : Nat → Nat) : WordOp → WordOp
  | .const w v => .const w v
  | .not w a => .not w (f a)
  | .and w a b => .and w (f a) (f b)
  | .or w a b => .or w (f a) (f b)
  | .xor w a b => .xor w (f a) (f b)
  | .add w a b => .add w (f a) (f b)
  | .sub w a b => .sub w (f a) (f b)
  | .mul w a b => .mul w (f a) (f b)
  | .shl w nw a s => .shl w nw (f a) (f s)
  | .lshr w nw a s => .lshr w nw (f a) (f s)
  | .ashr w nw a s => .ashr w nw (f a) (f s)
  | .eq w a b => .eq w (f a) (f b)
  | .ult w a b => .ult w (f a) (f b)
  | .slt w a b => .slt w (f a) (f b)
  | .extract aw lo len a => .extract aw lo len (f a)
  | .concat w1 w2 hi lo => .concat w1 w2 (f hi) (f lo)
  | .zext aw w' a => .zext aw w' (f a)
  | .sext aw w' a => .sext aw w' (f a)
  | .rep ew n a => .rep ew n (f a)
  | .ite w c t fl => .ite w (f c) (f t) (f fl)

/-- Recursively simplify `(aw, lo, len, a)` through `concat` and `extract` chains, returning
`Sum.inl aliasSlot` for full-width identity extracts or `Sum.inr simplifiedOp`. -/
def simplifyExtract (baseSlot : Nat) (stmts : Array WordOp) :
    Nat → Nat → Nat → Nat → Nat → Nat ⊕ WordOp
  | 0, aw, lo, len, a =>
    if lo == 0 && len == aw then Sum.inl a else Sum.inr (.extract aw lo len a)
  | fuel + 1, aw, lo, len, a =>
    if lo == 0 && len == aw then
      Sum.inl a
    else if a < baseSlot then
      Sum.inr (.extract aw lo len a)
    else
      match stmts[a - baseSlot]? with
      | some (.concat w1 w2 hi loS) =>
        if lo + len <= w2 then
          simplifyExtract baseSlot stmts fuel w2 lo len loS
        else if lo >= w2 && (lo - w2) + len <= w1 then
          simplifyExtract baseSlot stmts fuel w1 (lo - w2) len hi
        else
          Sum.inr (.extract aw lo len a)
      | some (.extract aw0 lo0 len0 a0) =>
        if lo + len <= len0 then
          simplifyExtract baseSlot stmts fuel aw0 (lo0 + lo) len a0
        else
          Sum.inr (.extract aw lo len a)
      | _ => Sum.inr (.extract aw lo len a)

/-- Fast structural hash of a `WordOp` for `O(1)` bucketed CSE. -/
def hashWordOp : WordOp → Nat
  | .const w v => w * 1315423911 + v.toNat * 2654435761 + 1
  | .not w a => w * 2654435761 + a * 40503 + 2
  | .and w a b => w * 2654435761 + a * 40503 + b * 97 + 3
  | .or w a b => w * 2654435761 + a * 40503 + b * 97 + 4
  | .xor w a b => w * 2654435761 + a * 40503 + b * 97 + 5
  | .add w a b => w * 2654435761 + a * 40503 + b * 97 + 6
  | .sub w a b => w * 2654435761 + a * 40503 + b * 97 + 7
  | .mul w a b => w * 2654435761 + a * 40503 + b * 97 + 8
  | .shl w nw a s => (w + nw * 31) * 2654435761 + a * 40503 + s * 97 + 9
  | .lshr w nw a s => (w + nw * 31) * 2654435761 + a * 40503 + s * 97 + 10
  | .ashr w nw a s => (w + nw * 31) * 2654435761 + a * 40503 + s * 97 + 11
  | .eq w a b => w * 2654435761 + a * 40503 + b * 97 + 12
  | .ult w a b => w * 2654435761 + a * 40503 + b * 97 + 13
  | .slt w a b => w * 2654435761 + a * 40503 + b * 97 + 14
  | .extract aw lo len a => (aw + lo * 31 + len * 131) * 2654435761 + a * 40503 + 15
  | .concat w1 w2 hi lo => (w1 + w2 * 31) * 2654435761 + hi * 40503 + lo * 97 + 16
  | .zext aw w' a => (aw + w' * 31) * 2654435761 + a * 40503 + 17
  | .sext aw w' a => (aw + w' * 31) * 2654435761 + a * 40503 + 18
  | .rep ew n a => (ew + n * 31) * 2654435761 + a * 40503 + 19
  | .ite w c t fl => w * 2654435761 + c * 65537 + t * 40503 + fl * 97 + 20

/-- Peel `extract(concat(...))` funnels, run global structural CSE + identity folding, and
compact dead wide `concat`s on a well-formed `SimModule` (no-op if `!m.checkWf`; blackbox
outputs are exempted from CSE and `debugSignals` are rooted and remapped). -/
def optimizeSimModule {In Reg Out : List Nat} (m : SimModule In Reg Out) :
    SimModule In Reg Out :=
  if !m.checkWf then m
  else Id.run do
    let baseSlot := In.length + Reg.length
    let mut isBbOut : Array Bool := Array.replicate m.stmts.size false
    for bb in m.blackboxes do
      for s in bb.outSlots do
        if s >= baseSlot && s - baseSlot < isBbOut.size then
          isBbOut := isBbOut.set! (s - baseSlot) true
    let nBuckets := 4096
    let mut cseTable : Array (List (WordOp × Nat)) := Array.replicate nBuckets []
    let mut optStmts : Array WordOp := #[]
    let mut aliasMap : Array Nat := (List.range baseSlot).toArray
    let resolve (s : Nat) (am : Array Nat) : Nat := am.getD s s
    for stmtIdx in [:m.stmts.size] do
      let rawOp := m.stmts.getD stmtIdx (.const 0 0#0)
      let op0 := mapWordOpSlots (fun s => resolve s aliasMap) rawOp
      if isBbOut.getD stmtIdx false then
        let ns := baseSlot + optStmts.size
        optStmts := optStmts.push op0
        aliasMap := aliasMap.push ns
      else
        let simplified : Nat ⊕ WordOp :=
          match op0 with
          | .extract aw lo len a => simplifyExtract baseSlot optStmts 256 aw lo len a
          | .zext aw w' a => if aw == w' then Sum.inl a else Sum.inr op0
          | .sext aw w' a => if aw == w' then Sum.inl a else Sum.inr op0
          | .and _ a b => if a == b then Sum.inl a else Sum.inr op0
          | .or _ a b => if a == b then Sum.inl a else Sum.inr op0
          | .ite _ _ t fl => if t == fl then Sum.inl t else Sum.inr op0
          | _ => Sum.inr op0
        match simplified with
        | Sum.inl targetSlot =>
          aliasMap := aliasMap.push targetSlot
        | Sum.inr newOp =>
          let bkt := hashWordOp newOp % nBuckets
          let chain := cseTable.getD bkt []
          match chain.find? (fun entry => entry.1 == newOp) with
          | some (_, existingSlot) =>
            aliasMap := aliasMap.push existingSlot
          | none =>
            let ns := baseSlot + optStmts.size
            optStmts := optStmts.push newOp
            cseTable := cseTable.set! bkt ((newOp, ns) :: chain)
            aliasMap := aliasMap.push ns
    -- Collect live roots after alias resolution
    let mut roots : Array Nat := #[]
    for p in m.outPorts do roots := roots.push (resolve p.slot aliasMap)
    for b in m.badSlots do roots := roots.push (resolve b aliasMap)
    for d in m.domains do
      if let some es := d.icgEnSlot? then roots := roots.push (resolve es aliasMap)
    for r in m.regs do
      roots := roots.push (resolve r.nextSlot aliasMap)
      if let some ar := r.asyncReset? then roots := roots.push (resolve ar.rstSlot aliasMap)
    for bb in m.blackboxes do
      for s in bb.inSlots do roots := roots.push (resolve s aliasMap)
      for s in bb.outSlots do roots := roots.push (resolve s aliasMap)
    for ds in m.debugSignals do roots := roots.push (resolve ds.slot aliasMap)
    -- Pass 2: Dead-statement compaction
    let liveIndices := collectCone baseSlot optStmts roots
    let mut dceMap : Array Nat := Array.replicate (baseSlot + optStmts.size) 0
    for i in [:baseSlot] do dceMap := dceMap.set! i i
    let mut finalStmts : Array WordOp := #[]
    for idx in liveIndices do
      let op := mapWordOpSlots (fun s => dceMap.getD s s) (optStmts.getD idx (.const 0 0#0))
      let ns := baseSlot + finalStmts.size
      finalStmts := finalStmts.push op
      dceMap := dceMap.set! (baseSlot + idx) ns
    let finalSlot (s : Nat) : Nat :=
      let s1 := resolve s aliasMap
      dceMap.getD s1 s1
    return {
      m with
      stmts := finalStmts
      domains := m.domains.map fun d =>
        { d with icgEnSlot? := d.icgEnSlot?.map finalSlot }
      regs := m.regs.map fun r =>
        { r with
          nextSlot := finalSlot r.nextSlot
          asyncReset? := r.asyncReset?.map fun ar => { ar with rstSlot := finalSlot ar.rstSlot } }
      outPorts := m.outPorts.map fun p => { p with slot := finalSlot p.slot }
      badSlots := m.badSlots.map finalSlot
      blackboxes := m.blackboxes.map fun bb =>
        { bb with inSlots := bb.inSlots.map finalSlot, outSlots := bb.outSlots.map finalSlot }
      debugSignals := m.debugSignals.map fun ds => { ds with slot := finalSlot ds.slot }
    }

/-- Lower an acyclic `ModWordPkg` root sequential function into a `SimModule` with named
ports, split-bank ICG (`clk` + `gclk`), and sliced non-zero async reset values. -/
def simOfModWordPkg (pkg : ModWordPkg) (cfg : ModSimCfg) :
    SimModule
      (cfg.inSlices.toList.map QFieldSlice.width)
      (cfg.stateSlices.toList.map QFieldSlice.width)
      (cfg.outSlices.toList.map QFieldSlice.width) :=
  optimizeSimModule <| Id.run do
    let nIn := cfg.inSlices.size
    let nReg := cfg.stateSlices.size
    let baseSlot := nIn + nReg
    let mut stmts : Array WordOp := #[]
    -- 1. Reconstruct `in_packed` from LSB-ordered `inSlices` (slots `0 .. nIn - 1`)
    let inSlotPairs := (List.range nIn).toArray.map fun i => (i, cfg.inSlices[i]!.width)
    let (stmts1, inPackedSlot) := emitConcatLsbSlots baseSlot stmts inSlotPairs
    stmts := stmts1
    -- 2. Reconstruct `state_q` from LSB-ordered `stateSlices` (slots `nIn .. nIn + nReg - 1`)
    let regSlotPairs := (List.range nReg).toArray.map fun i => (nIn + i, cfg.stateSlices[i]!.width)
    let (stmts2, statePackedSlot) := emitConcatLsbSlots baseSlot stmts regSlotPairs
    stmts := stmts2
    -- 3. `step_in = {state_q, in_packed}`
    let stepInSlot := baseSlot + stmts.size
    stmts := stmts.push (.concat cfg.stateW cfg.inW statePackedSlot inPackedSlot)
    -- 4. Inline root `pkg.fns.back` (guarding empty `pkg.fns` against `0 - 1` underflow)
    let stepOutW := cfg.stateW + cfg.outW
    let (stmts3, stepOutSlot) :=
      if pkg.fns.isEmpty then
        let zSlot := baseSlot + stmts.size
        (stmts.push (.const stepOutW (BitVec.ofNat stepOutW 0)), zSlot)
      else
        let rootIdx := pkg.fns.size - 1
        inlineModFnAux pkg (pkg.fns.size + 1) rootIdx stepInSlot baseSlot stmts
    stmts := stmts3
    -- 5. Extract `out_packed = step_out[outW - 1 : 0]` and `state_next = step_out[.. : outW]`
    let outPackedSlot := baseSlot + stmts.size
    stmts := stmts.push (.extract stepOutW 0 cfg.outW stepOutSlot)
    let stateNextSlot := baseSlot + stmts.size
    stmts := stmts.push (.extract stepOutW cfg.outW cfg.stateW stepOutSlot)
    -- 6. Extract optional 1-bit `rst_n` slot from `in_packed`
    let mut rstSlot? : Option (Nat × Bool × Nat) := none
    if let some (rstBit, actLow, fullMask) := cfg.asyncReset? then
      let rs := baseSlot + stmts.size
      stmts := stmts.push (.extract cfg.inW rstBit 1 inPackedSlot)
      rstSlot? := some (rs, actLow, fullMask)
    -- 7. Extract optional 1-bit ICG `clk_en` slot from `out_packed`
    let mut icgSlot? : Option (Nat × Nat × Nat) := none
    if let some (gLo, gHi, enBit) := cfg.icg? then
      let es := baseSlot + stmts.size
      stmts := stmts.push (.extract cfg.outW enBit 1 outPackedSlot)
      icgSlot? := some (gLo, gHi, es)
    -- 8. Build `domains`
    let domains : Array ClockDomain :=
      match icgSlot? with
      | none => #[{ id := 0, name := "clk", edge := .pos, icgEnSlot? := none }]
      | some (_, _, es) =>
        #[ { id := 0, name := "clk", edge := .pos, icgEnSlot? := none }
         , { id := 1, name := "gclk", edge := .pos, icgEnSlot? := some es } ]
    -- 9. Extract each `RegDesc` next-state slice + domain assignment + sliced `AsyncReset`
    let mut regDescs : Array RegDesc := #[]
    let mut latchReset : Array LatchReset := #[]
    for i in [:nReg] do
      let sl := cfg.stateSlices[i]!
      let nxtS := baseSlot + stmts.size
      stmts := stmts.push (.extract cfg.stateW sl.offset sl.width stateNextSlot)
      let domId : Nat :=
        match icgSlot? with
        | some (gLo, gHi, _) =>
          if gLo <= sl.offset && sl.offset + sl.width <= gHi then 1 else 0
        | none => 0
      let sliceRstVal : Nat :=
        match rstSlot? with
        | some (_, _, fullMask) =>
          (fullMask >>> sl.offset) % (1 <<< sl.width)
        | none => 0
      let ar? : Option AsyncReset :=
        match rstSlot? with
        | some (rs, actLow, _) =>
          some { rstSlot := rs, activeLow := actLow, resetValNat := sliceRstVal }
        | none => none
      for b in [:sl.width] do
        let bitSet := ((sliceRstVal >>> b) &&& 1) == 1
        latchReset := latchReset.push (if bitSet then .one else .zero)
      regDescs := regDescs.push {
        name := sl.name
        width := sl.width
        domainId := domId
        nextSlot := nxtS
        asyncReset? := ar?
        isCdcSync := false
        initVal? := some sliceRstVal
      }
    -- 10. Build `inPorts` and `outPorts`
    let mut inPorts : Array PortDesc := #[]
    for i in [:nIn] do
      let sl := cfg.inSlices[i]!
      inPorts := inPorts.push { name := sl.name, width := sl.width, slot := i }
    let mut outPorts : Array PortDesc := #[]
    for i in [:cfg.outSlices.size] do
      let sl := cfg.outSlices[i]!
      let outS := baseSlot + stmts.size
      stmts := stmts.push (.extract cfg.outW sl.offset sl.width outPackedSlot)
      outPorts := outPorts.push { name := sl.name, width := sl.width, slot := outS }
    return {
      name := cfg.name
      latchReset := latchReset
      stmts := stmts
      domains := domains
      regs := regDescs
      inPorts := inPorts
      outPorts := outPorts
      badSlots := #[]
      blackboxes := #[]
      debugSignals := #[]
    }

end

/-! ## 4. Formal Soundness & Well-Formedness Theorems for `simOfQSeq` (`<= std3`) -/

public section

/-- `simOfQSeq` produces a well-formed `SimModule` for every well-formed `QSeqModule`. -/
theorem simOfQSeq_checkWf {In State Out : QType} (m : QSeqModule In State Out) (hwf : m.Wf) :
    (simOfQSeq m).checkWf = true :=
  SimModule.checkWf_ofWordModule m.name (flattenQSeq m) (flattenQSeq_checkWf m hwf)

/-- Single-cycle step equivalence between `simOfQSeq` (`domMask = 1`) and `QSeqModule.stepFn`. -/
theorem simOfQSeq_stepMask {In State Out : QType} (m : QSeqModule In State Out) (hwf : m.Wf)
    (st : State.interp) (inp : In.interp) :
    let (st', out) := m.stepFn st inp
    (simOfQSeq m).stepMask 1 (In.pack inp, ()) (State.pack st, ()) =
      ((State.pack st', ()), (Out.pack out, ())) := by
  unfold simOfQSeq
  rw [SimModule.stepMask_ofWordModule]
  exact flattenQSeq_sound m hwf st inp

/-- Multi-cycle `stateAt` equivalence between `simOfQSeq` and `QSeqModule.stateAt`. -/
theorem simOfQSeq_stateAt {In State Out : QType} (m : QSeqModule In State Out) (hwf : m.Wf)
    (s0 : State.interp) (inputs : Nat → In.interp) (t : Nat) :
    (simOfQSeq m).stateAt (State.pack s0, ()) (fun _ => 1)
        (fun k => (In.pack (inputs k), ())) t =
      (State.pack (m.stateAt s0 inputs t), ()) := by
  unfold simOfQSeq
  rw [SimModule.stateAt_ofWordModule]
  exact flattenQSeq_stateAt m hwf s0 inputs t

/-- Multi-cycle `runTrace` output equivalence between `simOfQSeq` and `QSeqModule.outAt`. -/
theorem simOfQSeq_outAt {In State Out : QType} (m : QSeqModule In State Out) (hwf : m.Wf)
    (s0 : State.interp) (inputs : Nat → In.interp) (t : Nat) :
    ((simOfQSeq m).runTrace (State.pack s0, ()) (fun _ => 1)
        (fun k => (In.pack (inputs k), ())) t).2 =
      (Out.pack (m.outAt s0 inputs t), ()) := by
  unfold simOfQSeq
  rw [SimModule.runTrace_ofWordModule]
  exact flattenQSeq_outAt m hwf s0 inputs t

#assert_std3 simOfQSeq_checkWf
#assert_std3 simOfQSeq_stepMask
#assert_std3 simOfQSeq_stateAt
#assert_std3 simOfQSeq_outAt

end

end LeanQbe.T.Examples.Quartz.Sim
