/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSpec
public import Std.Data.HashMap.Basic

/-!
# Fast `O(N)` Runtime Modular Witness & Gold AIG Emitter (`Quartz.Backend.WordAigNative.ModEmit`)

Fast, strashed, zero-copy-slice runtime emitters producing `MWW1` witnesses ready for verified
x86-64 `modWordToMiterCheckProc` (`NativeWordAig.wordAigReal`, `0` QBE/WP/ISA/Attest imports):
- `buildModWordToMiterWitnessBA`: compiles any acyclic `ModWordPkg` bottom-up into a fresh
  `(CecProb × pkgBA × cec2BA × mww1BA)` tuple.
- `compileModWordPkgToGoldAndMwwBA` / `buildBaochipModWordToMiterWitnessBA`: compiles a
  `ModWordPkg` (with `goldPiAlias` + `piConsts` folded cleanly at `rootInLits` and strashed AND
  gates) into `(gGold : AigerSeq, mww1BA : ByteArray)` whose gate & output literals match
  `projectAigerSeqOuts gGold poIdx` + `fastBuildStepMiterProb gGoldConn gImplConn fullRMap`
  bit-for-bit (including `nFree ≥ 0`, `poIdx`, and `rmap` + `invBit`).
- `buildModWordToMiterWitnessFromGoldBA`: attaches directly to an existing `(gGold, origProb)`
  pair (indexing `origProb.orig.nodes[0 .. gGold.A)` with duplicate-key support, `goldPiAlias`,
  `piConsts`, `poIdx`, and `rmapBind`) and verifies output alignment fail-closed.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Quartz.Backend

public section

/-- Canonical sorted AND key `(min a b, max a b)` for strashing and gate lookup. -/
private def mwNormPair (a b : UInt32) : UInt32 × UInt32 :=
  if a.toNat ≤ b.toNat then (a, b) else (b, a)

/-- Convert an `RMap` whose entries are all `.goldBit idx inv` into packed `2 * idx + inv` words
matching `MWW1`'s `rmapBind` table. -/
def rmapToRmapBind (rm : RMap) : Except String (Array UInt32) := do
  let mut out : Array UInt32 := Array.mkEmpty rm.entries.size
  for i in [0:rm.entries.size] do
    match rm.entries.getD i RMapEntry.free with
    | .goldBit idx inv =>
      out := out.push (UInt32.ofNat (2 * idx + if inv then 1 else 0))
    | .constVal _ =>
      .error s!"rmapToRmapBind: entry {i} is .constVal (only .goldBit supported by MWW1)"
    | .free =>
      .error s!"rmapToRmapBind: entry {i} is .free (only .goldBit supported by MWW1)"
  .ok out

/-- Build canonical root input literals (`State.pack st ++ In.pack inp`, so PI `0..goldI-1` sit at
bits `0..goldI-1` and state `0..goldL-1` sit at bits `goldI..goldI+goldL-1`) with `goldPiAlias`
(resolved transitively) and `piConsts` applied. -/
def buildGoldRootInLits (goldI goldL : Nat) (goldPiAlias : Std.HashMap Nat Nat)
    (piConsts : List (Nat × Bool)) : Array UInt32 := Id.run do
  let mut piConstArr : Array (Option Bool) := Array.replicate goldI none
  for (k, b) in piConsts do
    if k < goldI && (piConstArr[k]!).isNone then
      piConstArr := piConstArr.set! k (some b)
  let resolveAlias (p0 : Nat) : Nat := Id.run do
    let mut cur := p0
    for _ in [0:16] do
      match goldPiAlias.get? cur with
      | some nxt =>
        if nxt == cur then break
        cur := nxt
      | none => break
    return cur
  let mut out : Array UInt32 := Array.mkEmpty (goldI + goldL)
  for k in [0:goldI] do
    let tgt := resolveAlias k
    let lit : UInt32 :=
      match piConstArr.getD tgt none with
      | some true => 1
      | some false => 0
      | none => UInt32.ofNat (2 * (tgt + 1))
    out := out.push lit
  for u in [0:goldL] do
    out := out.push (UInt32.ofNat (2 * (goldI + 1 + u)))
  return out

private structure SlotSlice where
  off : Nat
  w   : Nat
  aux : Nat

private structure ModWitSt where
  nAtoms    : Nat
  emitMode  : Bool
  ands      : Array (UInt32 × UInt32)
  strash    : Std.HashMap (UInt32 × UInt32) UInt32
  extLookup : Std.HashMap (UInt32 × UInt32) (Array Nat)
  extCursor : Std.HashMap (UInt32 × UInt32) Nat
  frameMeta : Array (Nat × Nat)
  slotOff   : Array Nat
  slotW     : Array Nat
  slotAux   : Array Nat
  slotLits  : Array UInt32
  aux       : Array UInt32
  err?      : Option String := none

private def mwMkAnd (st : ModWitSt) (a b : UInt32) : ModWitSt × UInt32 :=
  if a == 0 || b == 0 then (st, 0)
  else if a == 1 then (st, b)
  else if b == 1 then (st, a)
  else if a == b then (st, a)
  else if a == (b ^^^ 1) then (st, 0)
  else
    let key := mwNormPair a b
    if st.emitMode then
      match st.strash.get? key with
      | some lit => (st, lit)
      | none =>
        let lit := UInt32.ofNat (2 * (st.nAtoms + st.ands.size))
        let st' := { st with
          ands := st.ands.push key
          strash := st.strash.insert key lit }
        (st', lit)
    else
      match st.extLookup.get? key with
      | some idxs =>
        let cur := st.extCursor.getD key 0
        let pick := if cur < idxs.size then cur else idxs.size - 1
        let idx := idxs[pick]!
        let lit := UInt32.ofNat (2 * (st.nAtoms + idx))
        let st' :=
          if cur + 1 < idxs.size then
            { st with extCursor := st.extCursor.insert key (cur + 1) }
          else st
        (st', lit)
      | none =>
        let msg := st.err?.getD
          s!"mwMkAnd: gate ({key.1}, {key.2}) not found in existing origProb"
        ({ st with err? := some msg }, 0)

private def mwMkOr (st : ModWitSt) (a b : UInt32) : ModWitSt × UInt32 :=
  let (st1, n) := mwMkAnd st (a ^^^ 1) (b ^^^ 1)
  (st1, n ^^^ 1)

private def mwMkXorAux (st : ModWitSt) (a b : UInt32) :
    ModWitSt × UInt32 × UInt32 × UInt32 :=
  let (st1, w1) := mwMkAnd st a b
  let (st2, w2) := mwMkAnd st1 (a ^^^ 1) (b ^^^ 1)
  let (st3, r)  := mwMkAnd st2 (w1 ^^^ 1) (w2 ^^^ 1)
  (st3, w1, w2, r)

private def mwMkIteAux (st : ModWitSt) (c t f : UInt32) :
    ModWitSt × UInt32 × UInt32 × UInt32 :=
  if t == f then (st, 0, 0, t)
  else
    let (st1, w1) := mwMkAnd st c t
    let (st2, w2) := mwMkAnd st1 (c ^^^ 1) f
    let (st3, r)  := mwMkOr st2 w1 w2
    (st3, w1, w2, r)

private def mwPushFaAux (aux : Array UInt32)
    (w1 w2 axb w3 w4 ab cAxb : UInt32) : Array UInt32 :=
  ((((((aux.push w1).push w2).push axb).push w3).push w4).push ab).push cAxb

private def mwMkFaStep (st : ModWitSt) (a b cin : UInt32) :
    ModWitSt × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let (st1, w1, w2, axb) := mwMkXorAux st a b
  let (st2, w3, w4, s)   := mwMkXorAux st1 axb cin
  let (st3, ab)          := mwMkAnd st2 a b
  let (st4, cAxb)        := mwMkAnd st3 axb cin
  let (st5, cout)        := mwMkOr st4 ab cAxb
  (st5, s, cout, w1, w2, axb, w3, w4, ab, cAxb)

private def mwAppendArr (dst src : Array UInt32) : Array UInt32 := Id.run do
  let mut d := dst
  for x in src do d := d.push x
  return d

private def emitPrimOp (st0 : ModWitSt) (localSlots : Array SlotSlice) (wop : WordOp) :
    ModWitSt × SlotSlice := Id.run do
  let mut st := st0
  let auxStart := st.aux.size
  let getSl (u : Nat) : SlotSlice := localSlots.getD u ⟨0, 0, 0⟩
  let getL (s : ModWitSt) (sl : SlotSlice) (j : Nat) : UInt32 :=
    s.slotLits.getD (sl.off + j) 0
  match wop with
  | .const w val =>
    if w == 0 then return (st, ⟨0, 0, 0⟩)
    else if w == 1 && st.slotLits.size ≥ 2 && st.slotLits[0]! == 0 && st.slotLits[1]! == 1 then
      return (st, ⟨if val.getLsbD 0 then 1 else 0, 1, 0⟩)
    else
      let off := st.slotLits.size
      let mut sl := st.slotLits
      for j in [0:w] do sl := sl.push (if val.getLsbD j then 1 else 0)
      return ({ st with slotLits := sl }, ⟨off, w, 0⟩)
  | .not w a =>
    let sa := getSl a
    let off := st.slotLits.size
    let mut sl := st.slotLits
    for j in [0:w] do sl := sl.push (sl.getD (sa.off + j) 0 ^^^ 1)
    return ({ st with slotLits := sl }, ⟨off, w, 0⟩)
  | .extract aw lo len a =>
    let sa := getSl a
    if lo + len ≤ aw then
      return (st, ⟨sa.off + lo, len, 0⟩)
    else
      let off := st.slotLits.size
      let mut sl := st.slotLits
      for j in [0:len] do
        sl := sl.push (if lo + j < aw then sl.getD (sa.off + lo + j) 0 else 0)
      return ({ st with slotLits := sl }, ⟨off, len, 0⟩)
  | .concat w1 w2 hi lo =>
    let shi := getSl hi; let slo := getSl lo
    if w1 == 0 then return (st, ⟨slo.off, w2, 0⟩)
    else if w2 == 0 then return (st, ⟨shi.off, w1, 0⟩)
    else if slo.off + w2 == shi.off then return (st, ⟨slo.off, w1 + w2, 0⟩)
    else
      let off := st.slotLits.size
      let mut sl := st.slotLits
      for j in [0:w2] do sl := sl.push (sl.getD (slo.off + j) 0)
      for j in [0:w1] do sl := sl.push (sl.getD (shi.off + j) 0)
      return ({ st with slotLits := sl }, ⟨off, w1 + w2, 0⟩)
  | .zext aw w' a =>
    let sa := getSl a
    if w' ≤ aw then return (st, ⟨sa.off, w', 0⟩)
    else
      let off := st.slotLits.size
      let mut sl := st.slotLits
      for j in [0:w'] do sl := sl.push (if j < aw then sl.getD (sa.off + j) 0 else 0)
      return ({ st with slotLits := sl }, ⟨off, w', 0⟩)
  | .sext aw w' a =>
    let sa := getSl a
    if w' ≤ aw then return (st, ⟨sa.off, w', 0⟩)
    else
      let off := st.slotLits.size
      let mut sl := st.slotLits
      let msb := if 0 < aw then sl.getD (sa.off + aw - 1) 0 else 0
      for j in [0:w'] do sl := sl.push (if j < aw then sl.getD (sa.off + j) 0 else msb)
      return ({ st with slotLits := sl }, ⟨off, w', 0⟩)
  | .rep ew n a =>
    let sa := getSl a
    if n == 0 || ew == 0 then return (st, ⟨0, 0, 0⟩)
    else if n == 1 then return (st, ⟨sa.off, ew, 0⟩)
    else
      let off := st.slotLits.size
      let mut sl := st.slotLits
      for _ in [0:n] do
        for k in [0:ew] do sl := sl.push (sl.getD (sa.off + k) 0)
      return ({ st with slotLits := sl }, ⟨off, ew * n, 0⟩)
  | .and w a b =>
    let sa := getSl a; let sb := getSl b
    let off := st.slotLits.size
    for j in [0:w] do
      let (st', r) := mwMkAnd st (getL st sa j) (getL st sb j)
      st := { st' with slotLits := st'.slotLits.push r }
    return (st, ⟨off, w, auxStart⟩)
  | .or w a b =>
    let sa := getSl a; let sb := getSl b
    let off := st.slotLits.size
    for j in [0:w] do
      let (st', r) := mwMkOr st (getL st sa j) (getL st sb j)
      st := { st' with slotLits := st'.slotLits.push r }
    return (st, ⟨off, w, auxStart⟩)
  | .xor w a b =>
    let sa := getSl a; let sb := getSl b
    let off := st.slotLits.size
    for j in [0:w] do
      let (st', w1, w2, r) := mwMkXorAux st (getL st sa j) (getL st sb j)
      st := { st' with aux := (st'.aux.push w1).push w2, slotLits := st'.slotLits.push r }
    return (st, ⟨off, w, auxStart⟩)
  | .add w a b =>
    let sa := getSl a; let sb := getSl b
    let off := st.slotLits.size
    let mut cin : UInt32 := 0
    for j in [0:w] do
      let (st', s, cout, w1, w2, axb, w3, w4, ab, cAxb) :=
        mwMkFaStep st (getL st sa j) (getL st sb j) cin
      let aux' := (mwPushFaAux st'.aux w1 w2 axb w3 w4 ab cAxb).push cout
      st := { st' with aux := aux', slotLits := st'.slotLits.push s }
      cin := cout
    return (st, ⟨off, w, auxStart⟩)
  | .sub w a b =>
    let sa := getSl a; let sb := getSl b
    let off := st.slotLits.size
    let mut cin : UInt32 := 1
    for j in [0:w] do
      let (st', s, cout, w1, w2, axb, w3, w4, ab, cAxb) :=
        mwMkFaStep st (getL st sa j) (getL st sb j ^^^ 1) cin
      let aux' := (mwPushFaAux st'.aux w1 w2 axb w3 w4 ab cAxb).push cout
      st := { st' with aux := aux', slotLits := st'.slotLits.push s }
      cin := cout
    return (st, ⟨off, w, auxStart⟩)
  | .mul w a b =>
    if w == 0 then return (st, ⟨0, 0, auxStart⟩)
    let sa := getSl a; let sb := getSl b
    let mut accVec : Array UInt32 := Array.mkEmpty w
    let mut aux0 : Array UInt32 := Array.mkEmpty (2 * w)
    let b0 := getL st sb 0
    for j in [0:w] do
      let (st', w1, w2, r) := mwMkIteAux st b0 (getL st sa j) 0
      st := st'; accVec := accVec.push r; aux0 := (aux0.push w1).push w2
    st := { st with aux := mwAppendArr (mwAppendArr st.aux accVec) aux0 }
    for k in [1:w] do
      let mut termVec : Array UInt32 := Array.mkEmpty w
      let mut muxAux : Array UInt32 := Array.mkEmpty (2 * w)
      let bk := getL st sb k
      for j in [0:w] do
        let aj := if k ≤ j then getL st sa (j - k) else 0
        let (st', w1, w2, r) := mwMkIteAux st bk aj 0
        st := st'; termVec := termVec.push r; muxAux := (muxAux.push w1).push w2
      let mut nextAcc : Array UInt32 := Array.mkEmpty w
      let mut addAux : Array UInt32 := Array.mkEmpty (8 * w)
      let mut cin : UInt32 := 0
      for j in [0:w] do
        let (st', s, cout, w1, w2, axb, w3, w4, ab, cAxb) :=
          mwMkFaStep st (accVec.getD j 0) (termVec.getD j 0) cin
        st := st'; nextAcc := nextAcc.push s
        addAux := (mwPushFaAux addAux w1 w2 axb w3 w4 ab cAxb).push cout
        cin := cout
      let aux1 := mwAppendArr (mwAppendArr st.aux termVec) muxAux
      st := { st with aux := mwAppendArr (mwAppendArr aux1 nextAcc) addAux }
      accVec := nextAcc
    let off := st.slotLits.size
    st := { st with slotLits := mwAppendArr st.slotLits accVec }
    return (st, ⟨off, w, auxStart⟩)
  | .shl w nw a s | .lshr w nw a s | .ashr w nw a s =>
    let kind := match wop with | .shl .. => 0 | .lshr .. => 1 | _ => 2
    let sa := getSl a; let ss := getSl s
    if nw == 0 then return (st, ⟨sa.off, w, auxStart⟩)
    let mut cur : Array UInt32 := Array.mkEmpty w
    for j in [0:w] do cur := cur.push (getL st sa j)
    for p in [0:nw] do
      let sp := getL st ss p
      let step := if p < 24 then 2 ^ p else w
      let mut nxt : Array UInt32 := Array.mkEmpty w
      let mut muxAux : Array UInt32 := Array.mkEmpty (2 * w)
      for j in [0:w] do
        let shLit := shiftBitLit kind w step (fun idx => cur.getD idx 0) j
        let (st', w1, w2, r) := mwMkIteAux st sp shLit (cur.getD j 0)
        st := st'; nxt := nxt.push r; muxAux := (muxAux.push w1).push w2
      st := { st with aux := mwAppendArr (mwAppendArr st.aux nxt) muxAux }
      cur := nxt
    let off := st.slotLits.size
    st := { st with slotLits := mwAppendArr st.slotLits cur }
    return (st, ⟨off, w, auxStart⟩)
  | .eq w a b =>
    let sa := getSl a; let sb := getSl b
    let mut acc : UInt32 := 1
    for j in [0:w] do
      let (st1, w1, w2, xj) := mwMkXorAux st (getL st sa j) (getL st sb j)
      let (st2, acc') := mwMkAnd st1 acc (xj ^^^ 1)
      st := { st2 with aux := (((st2.aux.push w1).push w2).push xj).push acc' }
      acc := acc'
    let off := st.slotLits.size
    st := { st with slotLits := st.slotLits.push acc }
    return (st, ⟨off, 1, auxStart⟩)
  | .ult w a b | .slt w a b =>
    let isSlt := match wop with | .slt .. => true | _ => false
    if w == 0 then
      let off := st.slotLits.size
      return ({ st with slotLits := st.slotLits.push 0 }, ⟨off, 1, auxStart⟩)
    let sa := getSl a; let sb := getSl b
    let mut cin : UInt32 := 1
    for j in [0:w] do
      let flip := isSlt && j == w - 1
      let al := if flip then getL st sa j ^^^ 1 else getL st sa j
      let bl := if flip then getL st sb j ^^^ 1 else getL st sb j
      let (st', s, cout, w1, w2, axb, w3, w4, ab, cAxb) := mwMkFaStep st al (bl ^^^ 1) cin
      let aux' := ((mwPushFaAux st'.aux w1 w2 axb w3 w4 ab cAxb).push s).push cout
      st := { st' with aux := aux' }
      cin := cout
    let off := st.slotLits.size
    st := { st with slotLits := st.slotLits.push (cin ^^^ 1) }
    return (st, ⟨off, 1, auxStart⟩)
  | .ite w c t f =>
    let sc := getSl c; let stSl := getSl t; let sfSl := getSl f
    let c0 := getL st sc 0
    if c0 == 1 then
      let mut ax := st.aux
      for j in [0:w] do ax := (ax.push (st.slotLits.getD (stSl.off + j) 0)).push 0
      return ({ st with aux := ax }, ⟨stSl.off, w, auxStart⟩)
    else if c0 == 0 then
      let mut ax := st.aux
      for j in [0:w] do ax := (ax.push 0).push (st.slotLits.getD (sfSl.off + j) 0)
      return ({ st with aux := ax }, ⟨sfSl.off, w, auxStart⟩)
    else if stSl.off == sfSl.off then
      let mut ax := st.aux
      for _ in [0:w] do ax := (ax.push 0).push 0
      return ({ st with aux := ax }, ⟨stSl.off, w, auxStart⟩)
    else
      let off := st.slotLits.size
      for j in [0:w] do
        let (st', w1, w2, r) := mwMkIteAux st c0 (getL st stSl j) (getL st sfSl j)
        st := { st' with aux := (st'.aux.push w1).push w2, slotLits := st'.slotLits.push r }
      return (st, ⟨off, w, auxStart⟩)

private partial def emitModFrame (pkg : ModWordPkg) (st0 : ModWitSt) (fnIdx : Nat)
    (inSlice : SlotSlice) : Except String (ModWitSt × Nat × SlotSlice) := do
  let some fn := pkg.fns[fnIdx]? | .error s!"emitModFrame: fnIdx {fnIdx} OOB"
  if inSlice.w != fn.inW then
    .error s!"emitModFrame fn {fnIdx}: inSlice.w={inSlice.w} != inW={fn.inW}"
  let mut st := st0
  let mut localSlots : Array SlotSlice := Array.mkEmpty (1 + fn.stmts.size)
  localSlots := localSlots.push ⟨inSlice.off, inSlice.w, 0⟩
  for op in fn.stmts do
    match op with
    | .call calleeIdx cInW cOutW argSlot =>
      if !(calleeIdx < fnIdx) then
        .error s!"emitModFrame fn {fnIdx}: non-acyclic call to {calleeIdx}"
      let argSl := localSlots.getD argSlot ⟨0, 0, 0⟩
      if argSl.w != cInW then
        .error s!"emitModFrame fn {fnIdx}: call arg width {argSl.w} != {cInW}"
      let (st1, childFr, childOutSl) ← emitModFrame pkg st calleeIdx argSl
      if childOutSl.w != cOutW then
        .error s!"emitModFrame fn {fnIdx}: child out width {childOutSl.w} != {cOutW}"
      st := st1
      localSlots := localSlots.push ⟨childOutSl.off, childOutSl.w, childFr⟩
    | .prim wop =>
      let (st1, outSl) := emitPrimOp st localSlots wop
      if let some err := st1.err? then .error err
      st := st1
      localSlots := localSlots.push outSl
  let frIdx := st.frameMeta.size
  let slotBase := st.slotOff.size
  let mut sOff := st.slotOff; let mut sW := st.slotW; let mut sAux := st.slotAux
  for sl in localSlots do
    sOff := sOff.push sl.off; sW := sW.push sl.w; sAux := sAux.push sl.aux
  let st' := { st with
    frameMeta := st.frameMeta.push (fnIdx, slotBase)
    slotOff := sOff, slotW := sW, slotAux := sAux }
  let rootOut := localSlots.getD fn.outSlot ⟨0, 0, 0⟩
  .ok (st', frIdx, rootOut)

/-- Compute exact `W2AG` byte spans `(fOff, fEnd)` for every function in `pkg` (and optionally
also emit `pkgBA`). -/
private def computeW2agSpans (pkg : ModWordPkg) (emitBytes : Bool) :
    Array (Nat × Nat) × ByteArray := Id.run do
  let mut spans : Array (Nat × Nat) := Array.mkEmpty pkg.fns.size
  let mut ba := if emitBytes then ByteArray.emptyWithCapacity 64 else ByteArray.empty
  let mut off : Nat := 12
  if emitBytes then
    ba := pushU32LE ba w2agMagic
    ba := pushU32LE ba w2agVersion
    ba := pushU32LE ba (UInt32.ofNat pkg.fns.size)
  for f in pkg.fns do
    let fOff := off
    if emitBytes then
      for w in encodeModWordFnWords f do
        ba := pushU32LE ba (UInt32.ofNat w)
      off := ba.size
    else
      off := off + 16
      for op in f.stmts do
        let step := match op with
          | .prim (.const w _) => 12 + 4 * ((w + 31) / 32)
          | .prim (.not ..) => 12
          | .prim (.and ..) | .prim (.or ..) | .prim (.xor ..)
          | .prim (.add ..) | .prim (.sub ..) | .prim (.mul ..)
          | .prim (.eq ..) | .prim (.ult ..) | .prim (.slt ..)
          | .prim (.zext ..) | .prim (.sext ..) | .prim (.rep ..) => 16
          | .prim (.shl ..) | .prim (.lshr ..) | .prim (.ashr ..)
          | .prim (.extract ..) | .prim (.concat ..) | .prim (.ite ..)
          | .call .. => 20
        off := off + step
    spans := spans.push (fOff, off)
  return (spans, ba)

/-- Serialize an `MWW1` witness `ByteArray` from completed `ModWitSt` (optionally shifting gate
literals `≥ gateMinNode` by `2 * gateNodeDelta` when `nFree > 0`). -/
private def serializeMww1BA (st : ModWitSt) (fnSpans : Array (Nat × Nat))
    (rootStateW rootOutW : Nat) (poIdx : Array Nat) (rmapBind : Array UInt32)
    (gateMinNode : Nat := 0) (gateNodeDelta : Nat := 0) : ByteArray := Id.run do
  let nFns := fnSpans.size
  let nFrames := st.frameMeta.size
  let nTotalSlots := st.slotOff.size
  let nSlotLits := st.slotLits.size
  let nAux := st.aux.size
  let nConnPo := poIdx.size
  let nFlop := rmapBind.size
  let totW := mwwTotalBytes nFns nFrames nTotalSlots nSlotLits nAux nConnPo nFlop
  let mut witBA := ByteArray.emptyWithCapacity totW
  witBA := pushU32LE witBA mww1Magic
  witBA := pushU32LE witBA (UInt32.ofNat nFns)
  witBA := pushU32LE witBA (UInt32.ofNat nFrames)
  witBA := pushU32LE witBA (UInt32.ofNat nTotalSlots)
  witBA := pushU32LE witBA (UInt32.ofNat nSlotLits)
  witBA := pushU32LE witBA (UInt32.ofNat nAux)
  witBA := pushU32LE witBA (UInt32.ofNat nConnPo)
  witBA := pushU32LE witBA (UInt32.ofNat nFlop)
  witBA := pushU32LE witBA (UInt32.ofNat rootStateW)
  witBA := pushU32LE witBA (UInt32.ofNat rootOutW)
  for (fOff, fEnd) in fnSpans do
    witBA := pushU32LE witBA (UInt32.ofNat fOff)
    witBA := pushU32LE witBA (UInt32.ofNat fEnd)
  for (fIdx, sBase) in st.frameMeta do
    witBA := pushU32LE witBA (UInt32.ofNat fIdx)
    witBA := pushU32LE witBA (UInt32.ofNat sBase)
  for s in [0:nTotalSlots] do
    witBA := pushU32LE witBA (UInt32.ofNat st.slotOff[s]!)
    witBA := pushU32LE witBA (UInt32.ofNat st.slotW[s]!)
    witBA := pushU32LE witBA (UInt32.ofNat st.slotAux[s]!)
  let shiftU := UInt32.ofNat (2 * gateNodeDelta)
  if gateNodeDelta == 0 then
    for l in st.slotLits do witBA := pushU32LE witBA l
    for l in st.aux do witBA := pushU32LE witBA l
  else
    for l in st.slotLits do
      let l' := if (l >>> 1).toNat ≥ gateMinNode then l + shiftU else l
      witBA := pushU32LE witBA l'
    for l in st.aux do
      let l' := if (l >>> 1).toNat ≥ gateMinNode then l + shiftU else l
      witBA := pushU32LE witBA l'
  for p in poIdx do witBA := pushU32LE witBA (UInt32.ofNat p)
  for rw_ in rmapBind do witBA := pushU32LE witBA rw_
  return witBA

private def mkFreshSt (nAtoms : Nat) (rootInLits : Array UInt32) : ModWitSt × SlotSlice :=
  let initLits := (#[(0 : UInt32), (1 : UInt32)] ++ rootInLits)
  let st : ModWitSt :=
    { nAtoms := nAtoms, emitMode := true, ands := #[], strash := {}
    , extLookup := {}, extCursor := {}, frameMeta := #[]
    , slotOff := #[], slotW := #[], slotAux := #[], slotLits := initLits, aux := #[] }
  (st, ⟨2, rootInLits.size, 0⟩)

/-- Fast runtime compiler & `MWW1` witness emitter: compiles a `ModWordPkg` bottom-up into a
`CEC2` `CecProb` (with identical `(l, l)` right-hand outputs if `rhsOuts?` is `none`, or paired
with `rhsOuts?`!), returning `(prob, pkgBA, cec2BA, mww1BA)` ready for `modWordToMiterCheckProc`. -/
def buildModWordToMiterWitnessBA (pkg : ModWordPkg)
    (nPiCec rootStateW rootOutW : Nat)
    (rootInLits : Array UInt32)
    (poIdx : Array Nat)
    (rmapBind : Array UInt32)
    (extraAnds : Array (UInt32 × UInt32) := #[])
    (rhsOuts? : Option (Array UInt32) := none) :
    Except String (CecProb × ByteArray × ByteArray × ByteArray) := do
  if pkg.fns.isEmpty then .error "buildModWordToMiterWitnessBA: empty ModWordPkg"
  let rootIdx := pkg.fns.size - 1
  let rootFn := pkg.fns[rootIdx]!
  if rootFn.outW != rootStateW + rootOutW then
    .error s!"buildModWordToMiterWitnessBA: root outW={rootFn.outW} != {rootStateW}+{rootOutW}"
  let (st0, inSl) := mkFreshSt (nPiCec + 1) rootInLits
  let (st1, _, rootOutSl) ← emitModFrame pkg st0 rootIdx inSl
  let nConnPo := poIdx.size
  let nFlop := rmapBind.size
  let mut lhsOuts : Array UInt32 := Array.mkEmpty (nConnPo + nFlop)
  for j in [0:nConnPo] do
    let p := poIdx[j]!
    if p ≥ rootOutW then .error s!"buildModWordToMiterWitnessBA: poIdx[{j}]={p} >= {rootOutW}"
    lhsOuts := lhsOuts.push (st1.slotLits.getD (rootOutSl.off + p) 0)
  for u in [0:nFlop] do
    let w := rmapBind[u]!
    let gIdx := (w >>> 1).toNat
    if gIdx ≥ rootStateW then
      .error s!"buildModWordToMiterWitnessBA: rmapBind[{u}] gIdx={gIdx} >= {rootStateW}"
    lhsOuts := lhsOuts.push (st1.slotLits.getD (rootOutSl.off + rootOutW + gIdx) 0 ^^^ (w &&& 1))
  let rhsOuts := rhsOuts?.getD lhsOuts
  if rhsOuts.size != lhsOuts.size then
    .error s!"buildModWordToMiterWitnessBA: rhsOuts.size={rhsOuts.size} != {lhsOuts.size}"
  let mut outs : List (UInt32 × UInt32) := []
  for k in [0:lhsOuts.size] do
    let idx := lhsOuts.size - 1 - k
    outs := (lhsOuts[idx]!, rhsOuts[idx]!) :: outs
  let prob : CecProb := { orig := { A := nPiCec, nodes := st1.ands ++ extraAnds }, outs := outs }
  let (fnSpans, pkgBA) := computeW2agSpans pkg true
  let nG := prob.orig.nodes.size
  let nO := prob.outs.length
  let mut cec2BA := ByteArray.emptyWithCapacity (20 + 8 * nG + 8 * nO)
  cec2BA := pushU32LE cec2BA cec2Magic
  cec2BA := pushU32LE cec2BA cec2Version
  cec2BA := pushU32LE cec2BA (UInt32.ofNat nPiCec)
  cec2BA := pushU32LE cec2BA (UInt32.ofNat nG)
  cec2BA := pushU32LE cec2BA (UInt32.ofNat nO)
  for (l, r) in prob.orig.nodes do
    cec2BA := pushU32LE cec2BA l; cec2BA := pushU32LE cec2BA r
  for (l1, l2) in prob.outs do
    cec2BA := pushU32LE cec2BA l1; cec2BA := pushU32LE cec2BA l2
  let witBA := serializeMww1BA st1 fnSpans rootStateW rootOutW poIdx rmapBind
  .ok (prob, pkgBA, cec2BA, witBA)

/-- Compile a `ModWordPkg` bottom-up with `goldPiAlias` + `piConsts` folded cleanly at
`rootInLits` (strashed AND gates, zero-copy `slotLits` slices) into BOTH:
1. A canonical, folded Gold `AigerSeq` (`I = goldI, L = goldL, O = goldO`, `0` unfolded
   `piConsts` or `ite(c, t, t)` gates) ready for `projectAigerSeqOuts` + `fastBuildStepMiterProb`,
2. The exact `MWW1` witness `ByteArray` targeting the resulting `origCec2BA` (even when `nFree > 0`
   free latches shift `origProb.orig.A = goldI + goldL + nFree`). -/
def compileModWordPkgToGoldAndMwwBA (pkg : ModWordPkg)
    (goldI goldL goldO : Nat)
    (goldPiAlias : Std.HashMap Nat Nat)
    (piConsts : List (Nat × Bool))
    (poIdx : Array Nat)
    (rmapBind : Array UInt32)
    (nFree : Nat := 0) :
    Except String (AigerSeq × ByteArray) := do
  if pkg.fns.isEmpty then .error "compileModWordPkgToGoldAndMwwBA: empty ModWordPkg"
  let rootIdx := pkg.fns.size - 1
  let rootFn := pkg.fns[rootIdx]!
  if rootFn.inW != goldI + goldL then
    .error s!"compileModWordPkgToGoldAndMwwBA: root inW={rootFn.inW} != {goldI}+{goldL}"
  if rootFn.outW != goldL + goldO then
    .error s!"compileModWordPkgToGoldAndMwwBA: root outW={rootFn.outW} != {goldL}+{goldO}"
  for j in [0:poIdx.size] do
    if poIdx[j]! ≥ goldO then
      .error s!"compileModWordPkgToGoldAndMwwBA: poIdx[{j}]={poIdx[j]!} >= {goldO}"
  for u in [0:rmapBind.size] do
    let gIdx := (rmapBind[u]! >>> 1).toNat
    if gIdx ≥ goldL then
      .error s!"compileModWordPkgToGoldAndMwwBA: rmapBind[{u}] gIdx={gIdx} >= {goldL}"
  let rootInLits := buildGoldRootInLits goldI goldL goldPiAlias piConsts
  let (st0, inSl) := mkFreshSt (goldI + goldL + 1) rootInLits
  let (st1, _, rootOutSl) ← emitModFrame pkg st0 rootIdx inSl
  let mut goldOuts : Array UInt32 := Array.mkEmpty goldO
  for p in [0:goldO] do
    goldOuts := goldOuts.push (st1.slotLits.getD (rootOutSl.off + p) 0)
  let mut goldLatchNext : Array UInt32 := Array.mkEmpty goldL
  for u in [0:goldL] do
    goldLatchNext := goldLatchNext.push (st1.slotLits.getD (rootOutSl.off + goldO + u) 0)
  let gGold : AigerSeq :=
    { I := goldI, L := goldL, O := goldO, A := st1.ands.size
    , latchNext := goldLatchNext, latchReset := Array.replicate goldL .zero
    , outs := goldOuts, ands := st1.ands }
  let (fnSpans, _) := computeW2agSpans pkg false
  let witBA := serializeMww1BA st1 fnSpans goldL goldO poIdx rmapBind
    (goldI + goldL + 1) nFree
  .ok (gGold, witBA)

/-- Convenience Baochip-1x wrapper over `compileModWordPkgToGoldAndMwwBA` taking `rm : RMap`
directly (computing `rmapBind` and `nFree = 0` from `rm.entries` and `rm.piConsts`). -/
def buildBaochipModWordToMiterWitnessBA (pkg : ModWordPkg)
    (goldI goldL goldO : Nat)
    (goldPiAlias : Std.HashMap Nat Nat)
    (rm : RMap)
    (poIdx : Array Nat) :
    Except String (AigerSeq × ByteArray) := do
  let rmapBind ← rmapToRmapBind rm
  compileModWordPkgToGoldAndMwwBA pkg goldI goldL goldO goldPiAlias rm.piConsts poIdx rmapBind 0

/-- Attach a `ModWordPkg` directly to an existing `(gGold, origProb)` pair (e.g. produced by
`compileModWordPkgToGoldAndMwwBA` + `fastBuildStepMiterProb`, or any strashed/unstrashed `gGold`
whose `origProb.orig.nodes[0 .. gGold.A)` gates satisfy `wa_check_and`/`wa_check_ite`):
- Indexes `origProb.orig.nodes[0 .. gGold.A)` with duplicate-key cursor support,
- Applies `goldPiAlias`, `rm.piConsts`, and `fastBuildStepMiterProb`'s exact literal re-indexing,
- Verifies bit-for-bit agreement with `origProb.outs[0 .. poIdx.size + rmapBind.size - 1].1`
  fail-closed before returning `mww1BA`. -/
def buildModWordToMiterWitnessFromGoldBA (pkg : ModWordPkg)
    (gGold : AigerSeq) (origProb : CecProb)
    (goldPiAlias : Std.HashMap Nat Nat) (rm : RMap) (poIdx : Array Nat) :
    Except String ByteArray := do
  if pkg.fns.isEmpty then .error "buildModWordToMiterWitnessFromGoldBA: empty ModWordPkg"
  let rootIdx := pkg.fns.size - 1
  let rootFn := pkg.fns[rootIdx]!
  if rootFn.inW != gGold.I + gGold.L then
    .error s!"buildModWordToMiterWitnessFromGoldBA: inW={rootFn.inW} != {gGold.I}+{gGold.L}"
  if rootFn.outW != gGold.L + gGold.O then
    .error s!"buildModWordToMiterWitnessFromGoldBA: outW={rootFn.outW} != {gGold.L}+{gGold.O}"
  let rmapBind ← rmapToRmapBind rm
  if poIdx.size + rmapBind.size != origProb.outs.length then
    .error <| s!"buildModWordToMiterWitnessFromGoldBA: " ++
      s!"outs={poIdx.size + rmapBind.size} != {origProb.outs.length}"
  if gGold.A > origProb.orig.nodes.size then
    .error <| s!"buildModWordToMiterWitnessFromGoldBA: " ++
      s!"gGold.A={gGold.A} > orig.nodes={origProb.orig.nodes.size}"
  let mut extLookup : Std.HashMap (UInt32 × UInt32) (Array Nat) :=
    Std.HashMap.emptyWithCapacity (gGold.A + 16)
  for idx in [0:gGold.A] do
    let (a, b) := origProb.orig.nodes[idx]!
    let key := mwNormPair a b
    let prev := extLookup.getD key #[]
    extLookup := extLookup.insert key (prev.push idx)
  let rootInLits := buildGoldRootInLits gGold.I gGold.L goldPiAlias rm.piConsts
  let initLits := #[(0 : UInt32), (1 : UInt32)] ++ rootInLits
  let st0 : ModWitSt :=
    { nAtoms := origProb.orig.A + 1, emitMode := false, ands := #[], strash := {}
    , extLookup := extLookup, extCursor := {}, frameMeta := #[]
    , slotOff := #[], slotW := #[], slotAux := #[], slotLits := initLits, aux := #[] }
  let (st1, _, rootOutSl) ← emitModFrame pkg st0 rootIdx ⟨2, rootInLits.size, 0⟩
  let outsArr := origProb.outs.toArray
  for j in [0:poIdx.size] do
    let p := poIdx[j]!
    if p ≥ gGold.O then
      .error s!"buildModWordToMiterWitnessFromGoldBA: poIdx[{j}]={p} >= {gGold.O}"
    let got := st1.slotLits.getD (rootOutSl.off + p) 0
    let exp := (outsArr[j]!).1
    if got != exp then
      .error s!"buildModWordToMiterWitnessFromGoldBA: PO[{j}] (p={p}) lit {got} != orig {exp}"
  for u in [0:rmapBind.size] do
    let w := rmapBind[u]!
    let gIdx := (w >>> 1).toNat
    if gIdx ≥ gGold.L then
      .error s!"buildModWordToMiterWitnessFromGoldBA: rmap[{u}] gIdx={gIdx} >= {gGold.L}"
    let got := st1.slotLits.getD (rootOutSl.off + gGold.O + gIdx) 0 ^^^ (w &&& 1)
    let exp := (outsArr[poIdx.size + u]!).1
    if got != exp then
      .error s!"buildModWordToMiterWitnessFromGoldBA: flop[{u}] lit {got} != orig {exp}"
  let (fnSpans, _) := computeW2agSpans pkg false
  .ok (serializeMww1BA st1 fnSpans gGold.L gGold.O poIdx rmapBind)

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
