/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSpec

/-!
# Fast Runtime Modular Witness Emitter (`Quartz.Backend.WordAigNative.ModEmit`)

Compiles any acyclic `ModWordPkg` bottom-up through dynamic call frames into a `CEC2` `CecProb`
and its `MWW1` witness buffer ready for verified x86-64 `modWordToMiterCheckProc` (`<= std3`,
`0` QBE/WP/ISA/FastInterp/Kissat/Attest imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Quartz.Backend

public section

private structure ModWitSt where
  nAtoms    : Nat
  ands      : Array (UInt32 × UInt32)
  frameMeta : Array (Nat × Nat)
  slotOff   : Array Nat
  slotW     : Array Nat
  slotAux   : Array Nat
  slotLits  : Array UInt32
  aux       : Array UInt32

private def mwMkAnd (st : ModWitSt) (a b : UInt32) : ModWitSt × UInt32 :=
  if a == 0 || b == 0 then (st, 0)
  else if a == 1 then (st, b)
  else if b == 1 then (st, a)
  else if a == b then (st, a)
  else if a == (b ^^^ 1) then (st, 0)
  else
    let (l, r) := if a.toNat ≤ b.toNat then (a, b) else (b, a)
    let lit := UInt32.ofNat (2 * (st.nAtoms + st.ands.size))
    ({ st with ands := st.ands.push (l, r) }, lit)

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

private def mwMkFaAux (st : ModWitSt) (a b cin : UInt32) :
    ModWitSt × UInt32 × UInt32 × Array UInt32 :=
  let (st1, w1, w2, axb) := mwMkXorAux st a b
  let (st2, w3, w4, s)   := mwMkXorAux st1 axb cin
  let (st3, ab)          := mwMkAnd st2 a b
  let (st4, cAxb)        := mwMkAnd st3 axb cin
  let (st5, cout)        := mwMkOr st4 ab cAxb
  (st5, s, cout, #[w1, w2, axb, w3, w4, ab, cAxb])

private partial def emitModFrame (pkg : ModWordPkg) (st0 : ModWitSt) (fnIdx : Nat)
    (inLits : Array UInt32) : Except String (ModWitSt × Nat × Array UInt32) := do
  let some fn := pkg.fns[fnIdx]? | .error s!"emitModFrame: fnIdx {fnIdx} OOB"
  if inLits.size != fn.inW then
    .error s!"emitModFrame fn {fnIdx}: inLits.size={inLits.size} != inW={fn.inW}"
  let mut st := st0
  let mut localLits : Array (Array UInt32) := Array.mkEmpty (1 + fn.stmts.size)
  let mut localAux : Array Nat := Array.mkEmpty (1 + fn.stmts.size)
  localLits := localLits.push inLits
  localAux := localAux.push 0
  let getL (ll : Array (Array UInt32)) (u j : Nat) : UInt32 := (ll.getD u #[]).getD j 0
  for op in fn.stmts do
    match op with
    | .call calleeIdx cInW cOutW argSlot =>
        if !(calleeIdx < fnIdx) then
          .error s!"emitModFrame fn {fnIdx}: non-acyclic call to {calleeIdx}"
        let argVec := localLits.getD argSlot #[]
        if argVec.size != cInW then
          .error s!"emitModFrame fn {fnIdx}: call arg width {argVec.size} != {cInW}"
        let (st1, childFr, childOut) ← emitModFrame pkg st calleeIdx argVec
        if childOut.size != cOutW then
          .error s!"emitModFrame fn {fnIdx}: child out width {childOut.size} != {cOutW}"
        st := st1
        localLits := localLits.push childOut
        localAux := localAux.push childFr
    | .prim wop =>
        let auxStart := st.aux.size
        let mut outVec : Array UInt32 := Array.mkEmpty wop.outWidth
        match wop with
        | .const w val =>
            for j in [0:w] do outVec := outVec.push (if val.getLsbD j then 1 else 0)
        | .not w a =>
            for j in [0:w] do outVec := outVec.push (getL localLits a j ^^^ 1)
        | .and w a b =>
            for j in [0:w] do
              let (st', r) := mwMkAnd st (getL localLits a j) (getL localLits b j)
              st := st'; outVec := outVec.push r
        | .or w a b =>
            for j in [0:w] do
              let (st', r) := mwMkOr st (getL localLits a j) (getL localLits b j)
              st := st'; outVec := outVec.push r
        | .xor w a b =>
            for j in [0:w] do
              let (st', w1, w2, r) := mwMkXorAux st (getL localLits a j) (getL localLits b j)
              st := { st' with aux := (st'.aux.push w1).push w2 }; outVec := outVec.push r
        | .add w a b =>
            let mut cin : UInt32 := 0
            for j in [0:w] do
              let (st', s, cout, fa) := mwMkFaAux st (getL localLits a j) (getL localLits b j) cin
              st := { st' with aux := (st'.aux ++ fa).push cout }
              outVec := outVec.push s; cin := cout
        | .sub w a b =>
            let mut cin : UInt32 := 1
            for j in [0:w] do
              let (st', s, cout, fa) :=
                mwMkFaAux st (getL localLits a j) (getL localLits b j ^^^ 1) cin
              st := { st' with aux := (st'.aux ++ fa).push cout }
              outVec := outVec.push s; cin := cout
        | .mul w a b =>
            if w > 0 then
              let mut accVec : Array UInt32 := Array.mkEmpty w
              let mut aux0 : Array UInt32 := Array.mkEmpty (2 * w)
              let b0 := getL localLits b 0
              for j in [0:w] do
                let (st', w1, w2, r) := mwMkIteAux st b0 (getL localLits a j) 0
                st := st'; accVec := accVec.push r; aux0 := (aux0.push w1).push w2
              st := { st with aux := st.aux ++ accVec ++ aux0 }
              for k in [1:w] do
                let mut termVec : Array UInt32 := Array.mkEmpty w
                let mut muxAux : Array UInt32 := Array.mkEmpty (2 * w)
                let bk := getL localLits b k
                for j in [0:w] do
                  let aj := if k ≤ j then getL localLits a (j - k) else 0
                  let (st', w1, w2, r) := mwMkIteAux st bk aj 0
                  st := st'; termVec := termVec.push r; muxAux := (muxAux.push w1).push w2
                let mut nextAcc : Array UInt32 := Array.mkEmpty w
                let mut addAux : Array UInt32 := Array.mkEmpty (8 * w)
                let mut cin : UInt32 := 0
                for j in [0:w] do
                  let (st', s, cout, fa) :=
                    mwMkFaAux st (accVec.getD j 0) (termVec.getD j 0) cin
                  st := st'; nextAcc := nextAcc.push s
                  addAux := (addAux ++ fa).push cout; cin := cout
                st := { st with aux := st.aux ++ termVec ++ muxAux ++ nextAcc ++ addAux }
                accVec := nextAcc
              outVec := accVec
        | .shl w nw a s | .lshr w nw a s | .ashr w nw a s =>
            let kind := match wop with | .shl .. => 0 | .lshr .. => 1 | _ => 2
            let mut cur : Array UInt32 := (Array.range w).map fun j => getL localLits a j
            for p in [0:nw] do
              let sp := getL localLits s p
              let step := if p < 24 then 2 ^ p else w
              let mut nxt : Array UInt32 := Array.mkEmpty w
              let mut muxAux : Array UInt32 := Array.mkEmpty (2 * w)
              for j in [0:w] do
                let shLit := shiftBitLit kind w step (fun idx => cur.getD idx 0) j
                let (st', w1, w2, r) := mwMkIteAux st sp shLit (cur.getD j 0)
                st := st'; nxt := nxt.push r; muxAux := (muxAux.push w1).push w2
              st := { st with aux := st.aux ++ nxt ++ muxAux }
              cur := nxt
            outVec := cur
        | .eq w a b =>
            let mut acc : UInt32 := 1
            for j in [0:w] do
              let (st1, w1, w2, xj) := mwMkXorAux st (getL localLits a j) (getL localLits b j)
              let (st2, acc') := mwMkAnd st1 acc (xj ^^^ 1)
              st := { st2 with aux := (((st2.aux.push w1).push w2).push xj).push acc' }
              acc := acc'
            outVec := #[acc]
        | .ult w a b | .slt w a b =>
            let isSlt := match wop with | .slt .. => true | _ => false
            if w == 0 then outVec := #[0]
            else
              let mut cin : UInt32 := 1
              for j in [0:w] do
                let flip := isSlt && j == w - 1
                let al := if flip then getL localLits a j ^^^ 1 else getL localLits a j
                let bl := if flip then getL localLits b j ^^^ 1 else getL localLits b j
                let (st', s, cout, fa) := mwMkFaAux st al (bl ^^^ 1) cin
                st := { st' with aux := ((st'.aux ++ fa).push s).push cout }
                cin := cout
              outVec := #[cin ^^^ 1]
        | .extract aw lo len a =>
            for j in [0:len] do
              outVec := outVec.push (if lo + j < aw then getL localLits a (lo + j) else 0)
        | .concat w1 w2 hi lo =>
            for j in [0:w1 + w2] do
              outVec := outVec.push
                (if j < w2 then getL localLits lo j else getL localLits hi (j - w2))
        | .zext aw w' a =>
            for j in [0:w'] do
              outVec := outVec.push (if j < aw then getL localLits a j else 0)
        | .sext aw w' a =>
            for j in [0:w'] do
              let l := if j < aw then getL localLits a j
                       else if 0 < aw then getL localLits a (aw - 1) else 0
              outVec := outVec.push l
        | .rep ew n a =>
            for _ in [0:n] do
              for k in [0:ew] do outVec := outVec.push (getL localLits a k)
        | .ite w c t f =>
            let c0 := getL localLits c 0
            for j in [0:w] do
              let (st', w1, w2, r) := mwMkIteAux st c0 (getL localLits t j) (getL localLits f j)
              st := { st' with aux := (st'.aux.push w1).push w2 }; outVec := outVec.push r
        localLits := localLits.push outVec
        localAux := localAux.push auxStart
  let frIdx := st.frameMeta.size
  let slotBase := st.slotOff.size
  st := { st with frameMeta := st.frameMeta.push (fnIdx, slotBase) }
  for u in [0:localLits.size] do
    let lits := localLits[u]!
    let off := st.slotLits.size
    st := { st with
      slotOff := st.slotOff.push off
      slotW := st.slotW.push lits.size
      slotAux := st.slotAux.push (localAux[u]!)
      slotLits := st.slotLits ++ lits }
  let rootOut := localLits.getD fn.outSlot #[]
  .ok (st, frIdx, rootOut)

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
  let st0 : ModWitSt :=
    { nAtoms := nPiCec + 1, ands := #[], frameMeta := #[]
    , slotOff := #[], slotW := #[], slotAux := #[], slotLits := #[], aux := #[] }
  let (st1, _, rootOutLits) ← emitModFrame pkg st0 rootIdx rootInLits
  let nConnPo := poIdx.size
  let nFlop := rmapBind.size
  let mut lhsOuts : Array UInt32 := Array.mkEmpty (nConnPo + nFlop)
  for j in [0:nConnPo] do
    let p := poIdx[j]!
    if p ≥ rootOutW then .error s!"buildModWordToMiterWitnessBA: poIdx[{j}]={p} >= {rootOutW}"
    lhsOuts := lhsOuts.push (rootOutLits.getD p 0)
  for u in [0:nFlop] do
    let w := rmapBind[u]!
    let gIdx := (w >>> 1).toNat
    if gIdx ≥ rootStateW then
      .error s!"buildModWordToMiterWitnessBA: rmapBind[{u}] gIdx={gIdx} >= {rootStateW}"
    lhsOuts := lhsOuts.push ((rootOutLits.getD (rootOutW + gIdx) 0) ^^^ (w &&& 1))
  let rhsOuts := rhsOuts?.getD lhsOuts
  if rhsOuts.size != lhsOuts.size then
    .error s!"buildModWordToMiterWitnessBA: rhsOuts.size={rhsOuts.size} != {lhsOuts.size}"
  let mut outs : List (UInt32 × UInt32) := []
  for k in [0:lhsOuts.size] do
    let idx := lhsOuts.size - 1 - k
    outs := (lhsOuts[idx]!, rhsOuts[idx]!) :: outs
  let prob : CecProb := { orig := { A := nPiCec, nodes := st1.ands ++ extraAnds }, outs := outs }
  let mut pkgBA := ByteArray.emptyWithCapacity 64
  pkgBA := pushU32LE pkgBA w2agMagic
  pkgBA := pushU32LE pkgBA w2agVersion
  pkgBA := pushU32LE pkgBA (UInt32.ofNat pkg.fns.size)
  let mut fnSpans : Array (Nat × Nat) := Array.mkEmpty pkg.fns.size
  for f in pkg.fns do
    let fOff := pkgBA.size
    for w in encodeModWordFnWords f do
      pkgBA := pushU32LE pkgBA (UInt32.ofNat w)
    fnSpans := fnSpans.push (fOff, pkgBA.size)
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
  let nFns := pkg.fns.size
  let nFrames := st1.frameMeta.size
  let nTotalSlots := st1.slotOff.size
  let nSlotLits := st1.slotLits.size
  let nAux := st1.aux.size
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
    witBA := pushU32LE witBA (UInt32.ofNat fOff); witBA := pushU32LE witBA (UInt32.ofNat fEnd)
  for (fIdx, sBase) in st1.frameMeta do
    witBA := pushU32LE witBA (UInt32.ofNat fIdx); witBA := pushU32LE witBA (UInt32.ofNat sBase)
  for s in [0:nTotalSlots] do
    witBA := pushU32LE witBA (UInt32.ofNat st1.slotOff[s]!)
    witBA := pushU32LE witBA (UInt32.ofNat st1.slotW[s]!)
    witBA := pushU32LE witBA (UInt32.ofNat st1.slotAux[s]!)
  for l in st1.slotLits do witBA := pushU32LE witBA l
  for l in st1.aux do witBA := pushU32LE witBA l
  for p in poIdx do witBA := pushU32LE witBA (UInt32.ofNat p)
  for rw_ in rmapBind do witBA := pushU32LE witBA rw_
  .ok (prob, pkgBA, cec2BA, witBA)

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
