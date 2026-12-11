/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Spec
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Spec
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure-Lean Specification & Soundness of `ElabAigWire → CEC2` Miter Linkage (`MiterLinkSpec`)

Defines the compact little-endian `u32` wire format `EMAP` v1 (`magic = 0x50414D45`, `version = 1`)
linking a verified `ELAG` v1 `ElabAigWire` buffer (`elabBs`) directly to the RIGHT half of a
`CEC2` full 1-step miter buffer (`origBs`, `CecProb`):
- Header (`6` `u32` words `0..5`): `[magic, ver, nPi, nFlop, nConnPo, nAnd]`.
- `piMap` (`nPi` words at `6`): maps each raw `ELAG` PI to an `origProb` literal (`< maxOrigLit`,
  e.g. `0`, `1`, or `2 * (gp + 1)`) or `0xFFFFFFFF` (dead/unmapped PI).
- `flopMap` (`nFlop` words at `6 + nPi`): maps each `ELAG` flop `u` to its `origProb` current-state
  literal (`< maxOrigLit`, e.g. `2 * (goldI + 1 + rmap[u]) ^ invBit[u]`).
- `poMap` (`nConnPo` words at `6 + nPi + nFlop`): maps each connected PO `j < nConnPo` to its
  index `< w.nPo` in `w.poLits`.
- `gateMap` (`nAnd` words at `6 + nPi + nFlop + nConnPo`): maps each active `w.ands[k]` to its
  `origProb` literal (`< maxOrigLit`), or `0xFFFFFFFF` if COI-pruned (dead).

Main theorem (`elabWire_eq_origProb_right`, `<= std3`, `0` `sorry`, `0` Kissat/FastInterp):
composing `checkElabAigWire elabBs = true` and `checkElabToMiterWire elabBs origBs mapBs = true`
proves that for EVERY `origEnv : Nat → Bool`, the right-hand outputs of `origProb` (`0..nConnPo-1`
connected POs and `nConnPo..nConnPo+nFlop-1` next-state latches) agree bit-for-bit with the
concrete `ElabAigWire` sequential step function `elabWireSiliconStep`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. `EMAP` v1 Wire Format Constants, Parser & Encoder -/

/-- Little-endian `"EMAP"` magic (`0x50414D45`). -/
@[expose] def emapMagic : Nat := 0x50414D45

/-- Wire format version (`1`). -/
@[expose] def emapVersion : Nat := 1

/-- Sentinel `u32` literal marking a COI-pruned (dead) gate or unmapped dead PI. -/
@[expose] def emapDead : Nat := 0xFFFFFFFF

/-- Total number of `u32` words in an `EMAP` v1 buffer. -/
@[expose] def emapTotalWords (nPi nFlop nConnPo nAnd : Nat) : Nat :=
  6 + nPi + nFlop + nConnPo + nAnd

/-- Word offsets of each section inside an `EMAP` v1 buffer. -/
@[expose] def offEmapPi : Nat := 6
@[expose] def offEmapFlop (nPi : Nat) : Nat := 6 + nPi
@[expose] def offEmapPo (nPi nFlop : Nat) : Nat := 6 + nPi + nFlop
@[expose] def offEmapGate (nPi nFlop nConnPo : Nat) : Nat := 6 + nPi + nFlop + nConnPo

/-- Word offset of `orig.nodes` inside a `CEC2` buffer (`20` bytes = `5` words). -/
@[expose] def offCec2Gates : Nat := 5

/-- Word offset of `orig.outs` inside a `CEC2` buffer (`5 + 2 * origNGates`). -/
@[expose] def offCec2Outs (origNGates : Nat) : Nat := 5 + 2 * origNGates

/-- Parsed `EMAP` v1 structural witness map linking `ElabAigWire` to `CecProb`. -/
structure ElabToMiterMap where
  nPi     : Nat
  nFlop   : Nat
  nConnPo : Nat
  nAnd    : Nat
  piMap   : Array UInt32
  flopMap : Array UInt32
  poMap   : Array Nat
  gateMap : Array UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Parse an `EMAP` v1 byte list into `ElabToMiterMap`. -/
@[expose] def parseElabToMiterMap (bs : List UInt8) : Option ElabToMiterMap :=
  if bs.length < 24 then none
  else if rdWord bs 0 != emapMagic || rdWord bs 1 != emapVersion then none
  else
    let nPi     := rdWord bs 2
    let nFlop   := rdWord bs 3
    let nConnPo := rdWord bs 4
    let nAnd    := rdWord bs 5
    if bs.length != 4 * emapTotalWords nPi nFlop nConnPo nAnd then none
    else
      let oFl := offEmapFlop nPi
      let oPo := offEmapPo nPi nFlop
      let oG  := offEmapGate nPi nFlop nConnPo
      some
        { nPi := nPi, nFlop := nFlop, nConnPo := nConnPo, nAnd := nAnd
        , piMap   := Array.ofFn (n := nPi) fun i => rd32At bs (4 * (offEmapPi + i.val))
        , flopMap := Array.ofFn (n := nFlop) fun u => rd32At bs (4 * (oFl + u.val))
        , poMap   := Array.ofFn (n := nConnPo) fun j => rdWord bs (oPo + j.val)
        , gateMap := Array.ofFn (n := nAnd) fun k => rd32At bs (4 * (oG + k.val)) }

/-- Linear-time canonical `EMAP` v1 `ByteArray` encoder (`O(N)`). -/
def fastEncodeElabToMiterMapBA (m : ElabToMiterMap) : ByteArray := Id.run do
  let totW := emapTotalWords m.nPi m.nFlop m.nConnPo m.nAnd
  let mut ba := ByteArray.emptyWithCapacity (4 * totW)
  ba := pushU32LE ba (UInt32.ofNat emapMagic)
  ba := pushU32LE ba (UInt32.ofNat emapVersion)
  ba := pushU32LE ba (UInt32.ofNat m.nPi)
  ba := pushU32LE ba (UInt32.ofNat m.nFlop)
  ba := pushU32LE ba (UInt32.ofNat m.nConnPo)
  ba := pushU32LE ba (UInt32.ofNat m.nAnd)
  for i in [0:m.nPi] do ba := pushU32LE ba (m.piMap.getD i 0xFFFFFFFF)
  for u in [0:m.nFlop] do ba := pushU32LE ba (m.flopMap.getD u 0)
  for j in [0:m.nConnPo] do ba := pushU32LE ba (UInt32.ofNat (m.poMap.getD j 0))
  for k in [0:m.nAnd] do ba := pushU32LE ba (m.gateMap.getD k 0xFFFFFFFF)
  return ba

/-! ## 2. Exact Linear-Pass Checker (`checkElabToMiterWire`, Matched 1-to-1 by QBE-IR) -/

/-- Check that `outLit` denotes `la ∧ lb` in the `CEC2` AIG at word offset `5` of `origBs`
(with `origBase = 2 * (origNPi + 1)` and `origNGates` gates). Checks direct gate lookup FIRST
(handling unfolded `piConsts` gates such as `AND(0, x)`), then constant-folding / identities. -/
@[expose] def checkCec2AndEqWords (origBs : List UInt8)
    (origBase origNGates outLit la lb : Nat) : Bool :=
  let directHit :=
    if outLit < origBase || (outLit &&& 1) != 0 then false
    else
      let gIdx := (outLit - origBase) >>> 1
      if gIdx >= origNGates then false
      else
        let g0 := rdWord origBs (offCec2Gates + 2 * gIdx)
        let g1 := rdWord origBs (offCec2Gates + 2 * gIdx + 1)
        (g0 == la && g1 == lb) || (g0 == lb && g1 == la)
  if directHit then true
  else if la == 0 || lb == 0 || la == (lb ^^^ 1) then outLit == 0
  else if la == 1 then outLit == lb
  else if lb == 1 || la == lb then outLit == la
  else false

/-- Remap an `ELAG` literal `lit` through `mapBs` (`piMap`, `flopMap`, `gateMap`), returning
`emapDead` (`0xFFFFFFFF`) if `lit` is out of range or maps to a dead entry. -/
@[expose] def remapElabLitWords (mapBs : List UInt8) (nPi nFlop offGate nAnd lit : Nat) : Nat :=
  if lit < 2 then lit
  else
    let v   := lit >>> 1
    let pol := lit &&& 1
    let base :=
      if v ≤ nPi then rdWord mapBs (offEmapPi + (v - 1))
      else if v ≤ nPi + nFlop then rdWord mapBs (offEmapFlop nPi + (v - nPi - 1))
      else
        let gIdx := v - (nPi + nFlop + 1)
        if gIdx < nAnd then rdWord mapBs (offGate + gIdx) else emapDead
    if base == emapDead then emapDead else base ^^^ pol

/-- Check `EMAP` bounds: every `piMap[i]` is `< maxOrigLit` or `emapDead`, every `flopMap[u]` is
`< maxOrigLit`, and every `poMap[j]` is `< wNPo`. -/
@[expose] def checkEmapBoundsSection (mapBs : List UInt8)
    (nPi nFlop nConnPo wNPo maxOrigLit : Nat) : Bool :=
  allRange nPi (fun i =>
    let e := rdWord mapBs (offEmapPi + i)
    e < maxOrigLit || e == emapDead) &&
  allRange nFlop (fun u => rdWord mapBs (offEmapFlop nPi + u) < maxOrigLit) &&
  allRange nConnPo (fun j => rdWord mapBs (offEmapPo nPi nFlop + j) < wNPo)

/-- Check every active `ELAG` AND gate `k < nAnd`: if `gateMap[k] ≠ emapDead`, both remapped
inputs are `< maxOrigLit` and `checkCec2AndEqWords` holds in `origBs`. -/
@[expose] def checkEmapGatesSection (elabBs origBs mapBs : List UInt8)
    (nPi nFlop offGate nAnd origBase origNGates maxOrigLit : Nat) : Bool :=
  allRange nAnd fun k =>
    let mLit := rdWord mapBs (offGate + k)
    if mLit == emapDead then true
    else if mLit >= maxOrigLit then false
    else
      let a  := rdWord elabBs (offAnds + 2 * k)
      let b  := rdWord elabBs (offAnds + 2 * k + 1)
      let la := remapElabLitWords mapBs nPi nFlop offGate nAnd a
      let lb := remapElabLitWords mapBs nPi nFlop offGate nAnd b
      la < maxOrigLit && lb < maxOrigLit &&
      checkCec2AndEqWords origBs origBase origNGates mLit la lb

/-- Check every connected PO `j < nConnPo`: `remap(w.poLits[poMap[j]]) == orig.outs[j].2`. -/
@[expose] def checkEmapPosSection (elabBs origBs mapBs : List UInt8)
    (nPi nFlop nConnPo nAnd offElabPo offOrigOuts maxOrigLit : Nat) : Bool :=
  let oPoMap := offEmapPo nPi nFlop
  let oGate  := offEmapGate nPi nFlop nConnPo
  allRange nConnPo fun j =>
    let poIdx := rdWord mapBs (oPoMap + j)
    let wLit  := rdWord elabBs (offElabPo + 2 * poIdx + 1)
    let rLit  := remapElabLitWords mapBs nPi nFlop oGate nAnd wLit
    let oLit  := rdWord origBs (offOrigOuts + 2 * j + 1)
    rLit < maxOrigLit && rLit == oLit

/-- Check every flop next-state `u < nFlop`: `remap(w.flopNextLits[u]) == orig.outs[nConnPo+u].2`.
-/
@[expose] def checkEmapNextsSection (elabBs origBs mapBs : List UInt8)
    (nPi nFlop nConnPo nAnd offElabFlop offOrigLatchOuts maxOrigLit : Nat) : Bool :=
  let oGate := offEmapGate nPi nFlop nConnPo
  allRange nFlop fun u =>
    let wLit := rdWord elabBs (offElabFlop + 3 * u + 2)
    let rLit := remapElabLitWords mapBs nPi nFlop oGate nAnd wLit
    let oLit := rdWord origBs (offOrigLatchOuts + 2 * u + 1)
    rLit < maxOrigLit && rLit == oLit

/-- Complete `O(N)` linear-pass `ELAG → CEC2` miter-linkage validator (matched 1-to-1 by QBE-IR
`elab_to_miter_check`). -/
@[expose] def checkElabToMiterWire (elabBs origBs mapBs : List UInt8) : Bool :=
  if elabBs.length < 32 || origBs.length < 20 || mapBs.length < 24 then false
  else if rdWord elabBs 0 != elabAigMagic || rdWord elabBs 1 != elabAigVersion then false
  else if rdWord origBs 0 != cec2Magic.toNat || rdWord origBs 1 != cec2Version.toNat then false
  else if rdWord mapBs 0 != emapMagic || rdWord mapBs 1 != emapVersion then false
  else
    let numNets    := rdWord elabBs 2
    let nPi        := rdWord elabBs 3
    let nFlop      := rdWord elabBs 4
    let nPo        := rdWord elabBs 5
    let nAnd       := rdWord elabBs 6
    let nOp        := rdWord elabBs 7
    let origNPi    := rdWord origBs 2
    let origNGates := rdWord origBs 3
    let origNOut   := rdWord origBs 4
    let mNPi       := rdWord mapBs 2
    let mNFlop     := rdWord mapBs 3
    let nConnPo    := rdWord mapBs 4
    let mNAnd      := rdWord mapBs 5
    let elabTotW   := elabAigTotalWords numNets nPi nFlop nPo nAnd nOp
    let origTotW   := offCec2Outs origNGates + 2 * origNOut
    let mapTotW    := emapTotalWords mNPi mNFlop nConnPo mNAnd
    if elabBs.length != 4 * elabTotW || nPi + nFlop + 1 + nAnd > elabAigMaxVar then false
    else if origBs.length != 4 * origTotW ||
        origNPi + 1 + origNGates >= cecMaxNodes ||
        origNOut < 1 || origNOut > cecMaxOut then false
    else if mapBs.length != 4 * mapTotW ||
        mNPi != nPi || mNFlop != nFlop || mNAnd != nAnd ||
        nConnPo + nFlop != origNOut then false
    else
      let origBase         := 2 * (origNPi + 1)
      let maxOrigLit       := origBase + 2 * origNGates
      let oGate            := offEmapGate nPi nFlop nConnPo
      let offElabFlop      := offFlop nAnd numNets nPi
      let offElabPo        := offPo nAnd numNets nPi nFlop
      let offOrigOuts      := offCec2Outs origNGates
      let offOrigLatchOuts := offOrigOuts + 2 * nConnPo
      checkEmapBoundsSection mapBs nPi nFlop nConnPo nPo maxOrigLit &&
      checkEmapGatesSection elabBs origBs mapBs nPi nFlop oGate nAnd
        origBase origNGates maxOrigLit &&
      checkEmapPosSection elabBs origBs mapBs nPi nFlop nConnPo nAnd
        offElabPo offOrigOuts maxOrigLit &&
      checkEmapNextsSection elabBs origBs mapBs nPi nFlop nConnPo nAnd
        offElabFlop offOrigLatchOuts maxOrigLit

/-- Concrete sequential step function of a verified `ElabAigWire` under `poMap` (`<= std3`):
evaluates `w.toAig` on `(inp, st)` to produce `(nextState : Bits w.nFlop, connPo : Bits nConnPo)`.
-/
@[expose] def elabWireSiliconStep (w : ElabAigWire) (poMap : Array Nat) (nConnPo : Nat)
    (inp : Bits w.nPi) (st : Bits w.nFlop) : Bits w.nFlop × Bits nConnPo :=
  let ρW := encodeEnvRaw w.nPi w.nFlop inp st
  ( fun u => w.toAig.evalLit ρW (w.flopNextLits.getD u.val 0)
  , fun j => w.toAig.evalLit ρW (w.poLits.getD (poMap.getD j.val 0) 0) )

end

/-! ## 3. Soundness Proofs (`checkCec2AndEqWords_sound`, `elabWire_eq_origProb_right`, `<= std3`) -/

private theorem u32_ext {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_ofNat_toNat_eq {x : Nat} (hx : x < 2 ^ 32) :
    (UInt32.ofNat x).toNat = x := by
  change (BitVec.ofNat 32 x).toNat = x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem rd32At_eq_rdU32At {bs : List UInt8} {off : Nat} (h : off + 4 ≤ bs.length) :
    rd32At bs off = rdU32At bs off := by
  have h0 : off < bs.length := by omega
  have h1 : off + 1 < bs.length := by omega
  have h2 : off + 2 < bs.length := by omega
  have h3 : off + 3 < bs.length := by omega
  simp [rd32At, rdU32At, h, List.getD_eq_getElem?_getD, h0, h1, h2, h3]

private theorem u32_xor_one_toNat {x : Nat} (hx : x < 2 ^ 32) :
    (UInt32.ofNat x ^^^ 1).toNat = x ^^^ 1 := by
  have h1 : (UInt32.ofNat x).toNat = x := u32_ofNat_toNat_eq hx
  have h2 : (1 : UInt32).toNat = 1 := rfl
  rw [UInt32.toNat_xor, h1, h2]

private theorem evalLit_xor_one (g : Aig) (ρ : Nat → Bool) {x : Nat} (hx : x < 2 ^ 32) :
    g.evalLit ρ (UInt32.ofNat (x ^^^ 1)) = !(g.evalLit ρ (UInt32.ofNat x)) := by
  have hlt : x ^^^ 1 < 2 ^ 32 := by
    have hbv : (BitVec.ofNat 32 x ^^^ 1#32).toNat = x ^^^ 1 := by
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; rfl
    rw [← hbv]; exact (BitVec.ofNat 32 x ^^^ 1#32).isLt
  have hEq : UInt32.ofNat (x ^^^ 1) = UInt32.ofNat x ^^^ 1 :=
    u32_ext (by rw [u32_xor_one_toNat hx, u32_ofNat_toNat_eq hlt])
  rw [hEq, Aig.evalLit_xor_one]

private theorem evalLit_ofNat_zero (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofNat 0) = false := Aig.evalLit_zero g ρ

private theorem evalLit_ofNat_one (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofNat 1) = true := Aig.evalLit_one g ρ

private theorem evalLit_ofNat_eq_of_toNat {g : Aig} {ρ : Nat → Bool} {u : UInt32} {x : Nat}
    (h : u.toNat = x) : g.evalLit ρ (UInt32.ofNat x) = g.evalLit ρ u := by
  congr 1; exact u32_ext (by rw [u32_ofNat_toNat_eq (h ▸ u.toNat_lt), h])

private theorem nat_xor_one_lt_even {a m : Nat} (hm : m % 2 = 0) (ha : a ^^^ 1 < m) : a < m := by
  have hdiv : (a ^^^ 1) / 2 = a / 2 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
        Nat.testBit_xor]
    have h1 : Nat.testBit 1 (i + 1) = false := by
      have hpow : 2 ≤ 2 ^ (i + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ i + 1)
        simpa using this
      have hdz : 1 / 2 ^ (i + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdz]
    rw [h1]; simp
  omega

private theorem evalLit_remap_of_node {origAig wAig : Aig} {origEnv ρW : Nat → Bool}
    {mapBs : List UInt8} {nPi nFlop oGate nAnd maxOrigLit : Nat}
    (hEvenMax : maxOrigLit % 2 = 0) (hMax32 : maxOrigLit < 2 ^ 32)
    (hMaxDead : maxOrigLit < emapDead)
    (l : UInt32)
    (hNode :
      let r2 := remapElabLitWords mapBs nPi nFlop oGate nAnd (2 * (l >>> 1).toNat)
      r2 < maxOrigLit →
      origAig.evalLit origEnv (UInt32.ofNat r2) = wAig.evalNode ρW (l >>> 1).toNat)
    (hlRem : remapElabLitWords mapBs nPi nFlop oGate nAnd l.toNat < maxOrigLit) :
    origAig.evalLit origEnv
      (UInt32.ofNat (remapElabLitWords mapBs nPi nFlop oGate nAnd l.toNat)) =
    wAig.evalLit ρW l := by
  by_cases hl0 : l.toNat < 2
  · have hVal : l = 0 ∨ l = 1 := by
      by_cases h0 : l.toNat = 0
      · left; exact u32_ext h0
      · right; exact u32_ext (show l.toNat = (1 : UInt32).toNat by change l.toNat = 1; omega)
    rcases hVal with rfl | rfl
    · simp [remapElabLitWords, Aig.evalLit_zero]
    · simp [remapElabLitWords, Aig.evalLit_one]
  · have hDivL : l.toNat >>> 1 = (l >>> 1).toNat := by
      rw [UInt32.toNat_shiftRight]; rfl
    have hModL : l.toNat &&& 1 = (l &&& 1).toNat := by
      rw [UInt32.toNat_and]; rfl
    let v := (l >>> 1).toNat
    have h2Pos : ¬ (2 * v < 2) := by
      have : l.toNat >>> 1 = l.toNat / 2 := Nat.shiftRight_eq_div_pow _ 1; omega
    have h2Div : (2 * v) >>> 1 = v := by simp [Nat.shiftRight_eq_div_pow]
    have h2Mod : (2 * v) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
    have hPol : (l &&& 1).toNat = 0 ∨ (l &&& 1).toNat = 1 := by
      rw [← hModL, Nat.and_one_is_mod]; omega
    let base :=
      if v ≤ nPi then rdWord mapBs (offEmapPi + (v - 1))
      else if v ≤ nPi + nFlop then rdWord mapBs (offEmapFlop nPi + (v - nPi - 1))
      else
        let gIdx := v - (nPi + nFlop + 1)
        if gIdx < nAnd then rdWord mapBs (oGate + gIdx) else emapDead
    have hRemL : remapElabLitWords mapBs nPi nFlop oGate nAnd l.toNat =
        if base == emapDead then emapDead else base ^^^ (l &&& 1).toNat := by
      unfold remapElabLitWords; simp only [hl0, ↓reduceIte, hDivL, hModL]; rfl
    have hRem2 : remapElabLitWords mapBs nPi nFlop oGate nAnd (2 * v) =
        if base == emapDead then emapDead else base := by
      unfold remapElabLitWords
      simp only [h2Pos, ↓reduceIte, h2Div, h2Mod, Nat.xor_zero]; rfl
    rw [hRemL] at hlRem ⊢
    by_cases hDead : base = emapDead
    · simp only [hDead, beq_self_eq_true, ↓reduceIte] at hlRem; omega
    · simp only [beq_false_of_ne hDead, Bool.false_eq_true, ↓reduceIte] at hlRem ⊢
      have hBaseLt : base < maxOrigLit := by
        rcases hPol with hp0 | hp1
        · rw [hp0, Nat.xor_zero] at hlRem; exact hlRem
        · rw [hp1] at hlRem; exact nat_xor_one_lt_even hEvenMax hlRem
      have hNd : origAig.evalLit origEnv (UInt32.ofNat base) = wAig.evalNode ρW v := by
        have hlt2 : remapElabLitWords mapBs nPi nFlop oGate nAnd (2 * v) < maxOrigLit := by
          rw [hRem2]; simp [beq_false_of_ne hDead, hBaseLt]
        have hN := hNode hlt2
        rw [hRem2, beq_false_of_ne hDead] at hN
        exact hN
      rcases hPol with hp0 | hp1
      · have hB : ((l &&& 1) != 0) = false := by
          have : (l &&& 1) = 0 := u32_ext hp0; rw [this]; rfl
        rw [hp0, Nat.xor_zero]
        conv => rhs; unfold Aig.evalLit
        rw [hB, Bool.xor_false]; exact hNd
      · have hB : ((l &&& 1) != 0) = true := by
          have : (l &&& 1) = 1 := u32_ext (show (l &&& 1).toNat = (1 : UInt32).toNat from hp1)
          rw [this]; rfl
        rw [hp1, evalLit_xor_one _ _ (Nat.lt_trans hBaseLt hMax32)]
        conv => rhs; unfold Aig.evalLit
        rw [hB, Bool.xor_true]; exact congrArg (!·) hNd

public section

/-- Soundness of `checkCec2AndEqWords` against `parseCecProb origBs = some origProb` (`<= std3`).
-/
theorem checkCec2AndEqWords_sound {origBs : List UInt8} {origProb : CecProb}
    (hOrig : parseCecProb origBs = some origProb)
    {outLit la lb : Nat}
    (hOut32 : outLit < 2 ^ 32) (hLa32 : la < 2 ^ 32) (hLb32 : lb < 2 ^ 32)
    (hChk : checkCec2AndEqWords origBs (2 * (origProb.orig.A + 1))
      origProb.orig.nodes.size outLit la lb = true) :
    ∀ ρ : Nat → Bool,
      origProb.orig.evalLit ρ (UInt32.ofNat outLit) =
        (origProb.orig.evalLit ρ (UInt32.ofNat la) &&
         origProb.orig.evalLit ρ (UInt32.ofNat lb)) := by
  intro ρ
  have hLay := parseCecProb_layout hOrig
  unfold checkCec2AndEqWords at hChk
  dsimp only at hChk
  by_cases hDir :
      (if outLit < 2 * (origProb.orig.A + 1) || (outLit &&& 1) != 0 then false
       else
         let gIdx := (outLit - 2 * (origProb.orig.A + 1)) >>> 1
         if gIdx ≥ origProb.orig.nodes.size then false
         else
           let g0 := rdWord origBs (offCec2Gates + 2 * gIdx)
           let g1 := rdWord origBs (offCec2Gates + 2 * gIdx + 1)
           (g0 == la && g1 == lb) || (g0 == lb && g1 == la)) = true
  · by_cases hLow : (outLit < 2 * (origProb.orig.A + 1) || (outLit &&& 1) != 0) = true
    · rw [ite_eq_left hLow] at hDir; cases hDir
    · rw [ite_eq_right hLow] at hDir
      have hGe : 2 * (origProb.orig.A + 1) ≤ outLit := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hLow; omega
      have hEven : (outLit &&& 1) = 0 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hLow
        exact Classical.byContradiction fun hne => hLow (Or.inr hne)
      let gIdx := (outLit - 2 * (origProb.orig.A + 1)) >>> 1
      by_cases hGeN : gIdx ≥ origProb.orig.nodes.size
      · simp [gIdx, hGeN] at hDir
      · have hgLt : gIdx < origProb.orig.nodes.size := by omega
        simp only [gIdx, hGeN, ↓reduceIte] at hDir
        have hOutEven : outLit % 2 = 0 := by
          have := Nat.and_one_is_mod outLit; omega
        have hOutEq : outLit = 2 * (origProb.orig.A + 1 + gIdx) := by
          have : gIdx = (outLit - 2 * (origProb.orig.A + 1)) / 2 := by
            simp [gIdx, Nat.shiftRight_eq_div_pow]
          omega
        have hU32Div : (UInt32.ofNat outLit >>> 1).toNat = origProb.orig.A + 1 + gIdx := by
          rw [UInt32.toNat_shiftRight, u32_ofNat_toNat_eq hOut32]
          change outLit / 2 = _; omega
        have hU32And : (UInt32.ofNat outLit &&& 1) = 0 :=
          u32_ext (by rw [UInt32.toNat_and, u32_ofNat_toNat_eq hOut32]; exact hEven)
        have hEvalOut : origProb.orig.evalLit ρ (UInt32.ofNat outLit) =
            (origProb.orig.evalLit ρ (origProb.orig.nodes[gIdx]'hgLt).1 &&
             origProb.orig.evalLit ρ (origProb.orig.nodes[gIdx]'hgLt).2) := by
          conv => lhs; unfold Aig.evalLit
          rw [hU32Div, hU32And, show ((0 : UInt32) != 0) = false from rfl, Bool.xor_false]
          exact Aig.evalNode_gate hLay.orig_wf ρ hgLt
        rw [hEvalOut]
        have hG := hLay.gates_eq gIdx hgLt
        have hLenEq := hLay.len_eq
        have hg0 : (origProb.orig.nodes[gIdx]'hgLt).1.toNat =
            rdWord origBs (offCec2Gates + 2 * gIdx) := by
          have h1 : (origProb.orig.nodes[gIdx]'hgLt).1 = rdU32At origBs (20 + 8 * gIdx) := by
            rw [hG]
          rw [h1]; unfold rdWord offCec2Gates
          rw [show 20 + 8 * gIdx = 4 * (5 + 2 * gIdx) by omega,
              ← rd32At_eq_rdU32At (by omega)]
        have hg1 : (origProb.orig.nodes[gIdx]'hgLt).2.toNat =
            rdWord origBs (offCec2Gates + 2 * gIdx + 1) := by
          have h2 : (origProb.orig.nodes[gIdx]'hgLt).2 = rdU32At origBs (20 + 8 * gIdx + 4) := by
            rw [hG]
          rw [h2]; unfold rdWord offCec2Gates
          rw [show 20 + 8 * gIdx + 4 = 4 * (5 + 2 * gIdx + 1) by omega,
              ← rd32At_eq_rdU32At (by omega)]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hDir
        rcases hDir with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [← evalLit_ofNat_eq_of_toNat (hg0.trans h0),
              ← evalLit_ofNat_eq_of_toNat (hg1.trans h1)]
        · rw [← evalLit_ofNat_eq_of_toNat (hg0.trans h0),
              ← evalLit_ofNat_eq_of_toNat (hg1.trans h1), Bool.and_comm]
  · rw [ite_eq_right hDir] at hChk
    by_cases hZ : (la == 0 || lb == 0 || la == (lb ^^^ 1)) = true
    · simp only [hZ, ↓reduceIte, beq_iff_eq] at hChk
      rw [hChk, evalLit_ofNat_zero]
      simp only [Bool.or_eq_true, beq_iff_eq] at hZ
      rcases hZ with (rfl | rfl) | rfl
      · rw [evalLit_ofNat_zero]; rfl
      · rw [evalLit_ofNat_zero]; simp
      · rw [evalLit_xor_one _ _ hLb32]; cases origProb.orig.evalLit ρ (UInt32.ofNat lb) <;> rfl
    · simp only [Bool.eq_false_iff.mpr hZ, Bool.false_eq_true, ↓reduceIte] at hChk
      by_cases hLa1 : (la == 1) = true
      · simp only [hLa1, ↓reduceIte, beq_iff_eq] at hChk
        have h1 : la = 1 := beq_iff_eq.mp hLa1
        rw [hChk, h1, evalLit_ofNat_one]; rfl
      · simp only [Bool.eq_false_iff.mpr hLa1, Bool.false_eq_true, ↓reduceIte] at hChk
        by_cases hLb1 : (lb == 1 || la == lb) = true
        · simp only [hLb1, ↓reduceIte, beq_iff_eq] at hChk
          rw [hChk]
          simp only [Bool.or_eq_true, beq_iff_eq] at hLb1
          rcases hLb1 with rfl | rfl
          · rw [evalLit_ofNat_one]; simp
          · simp
        · simp [Bool.eq_false_iff.mpr hLb1] at hChk

/-- **End-to-End `ELAG → CEC2` Right-Half Soundness (`<= std3`):**
Composing `parseElabAigWire`, `parseCecProb`, `parseElabToMiterMap`, `w.toAig.Wf` (certified by
`checkElabAigWire_sound`), and `checkElabToMiterWire elabBs origBs mapBs = true` proves that for
EVERY `origEnv : Nat → Bool`, the right-hand outputs of `origProb` (`0..nConnPo-1` connected POs
and `nConnPo..nConnPo+w.nFlop-1` next-state latches) evaluate bit-for-bit identically to
`elabWireSiliconStep w m.poMap m.nConnPo wPiEnv wFlopEnv`. -/
theorem elabWire_eq_origProb_right
    {elabBs origBs mapBs : List UInt8}
    {w : ElabAigWire} {origProb : CecProb} {m : ElabToMiterMap}
    (hElabParse : parseElabAigWire elabBs = some w)
    (hElabWf : w.toAig.Wf)
    (hOrigParse : parseCecProb origBs = some origProb)
    (hMapParse : parseElabToMiterMap mapBs = some m)
    (hChk : checkElabToMiterWire elabBs origBs mapBs = true) :
    m.nPi = w.nPi ∧ m.nFlop = w.nFlop ∧ m.nAnd = w.nAnd ∧
    m.nConnPo + w.nFlop = origProb.outs.length ∧
    ∀ (origEnv : Nat → Bool),
      let wPiEnv : Bits w.nPi := fun i =>
        let ml := m.piMap.getD i.val 0xFFFFFFFF
        if ml == 0xFFFFFFFF then false else origProb.orig.evalLit origEnv ml
      let wFlopEnv : Bits w.nFlop := fun u =>
        origProb.orig.evalLit origEnv (m.flopMap.getD u.val 0)
      let (aSt', aOut') := elabWireSiliconStep w m.poMap m.nConnPo wPiEnv wFlopEnv
      (∀ j : Fin m.nConnPo,
        origProb.orig.evalLit origEnv (origProb.outs.getD j.val (0, 0)).2 = aOut' j) ∧
      (∀ u : Fin w.nFlop,
        origProb.orig.evalLit origEnv (origProb.outs.getD (m.nConnPo + u.val) (0, 0)).2 =
          aSt' u) := by
  have hLay := parseCecProb_layout hOrigParse
  have hOrigLen := hLay.len_eq
  unfold checkElabToMiterWire at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  dsimp only at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  split at hChk; · simp at hChk
  rename_i _hLenOk _hElabOk _hOrigOk _hMapOk _hElabSz _hOrigSz hMapSz
  have hWDef : w =
      { numNets := rdWord elabBs 2, nPi := rdWord elabBs 3, nFlop := rdWord elabBs 4
      , nPo := rdWord elabBs 5, nAnd := rdWord elabBs 6, nOp := rdWord elabBs 7
      , ands := Array.ofFn (n := rdWord elabBs 6) fun k =>
          (rd32At elabBs (4 * (offAnds + 2 * k.val)),
           rd32At elabBs (4 * (offAnds + 2 * k.val + 1)))
      , netToLit := Array.ofFn (n := rdWord elabBs 2) fun id =>
          rd32At elabBs (4 * (offNet (rdWord elabBs 6) + id.val))
      , piIds := Array.ofFn (n := rdWord elabBs 3) fun i =>
          rdWord elabBs (offPi (rdWord elabBs 6) (rdWord elabBs 2) + i.val)
      , flopQIds := Array.ofFn (n := rdWord elabBs 4) fun j =>
          rdWord elabBs (offFlop (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3) + 3 * j.val)
      , flopNextIds := Array.ofFn (n := rdWord elabBs 4) fun j =>
          rdWord elabBs
            (offFlop (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3) + 3 * j.val + 1)
      , flopNextLits := Array.ofFn (n := rdWord elabBs 4) fun j =>
          rd32At elabBs
            (4 * (offFlop (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3) + 3 * j.val + 2))
      , poIds := Array.ofFn (n := rdWord elabBs 5) fun k =>
          rdWord elabBs
            (offPo (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3) (rdWord elabBs 4) +
              2 * k.val)
      , poLits := Array.ofFn (n := rdWord elabBs 5) fun k =>
          rd32At elabBs
            (4 * (offPo (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3) (rdWord elabBs 4) +
              2 * k.val + 1))
      , ops := Array.ofFn (n := rdWord elabBs 7) fun k =>
          let oOp := offOp (rdWord elabBs 6) (rdWord elabBs 2) (rdWord elabBs 3)
            (rdWord elabBs 4) (rdWord elabBs 5)
          { outId := rdWord elabBs (oOp + 4 * k.val)
          , tag   := rdWord elabBs (oOp + 4 * k.val + 1)
          , aId   := rdWord elabBs (oOp + 4 * k.val + 2)
          , bId   := rdWord elabBs (oOp + 4 * k.val + 3) } } := by
    unfold parseElabAigWire at hElabParse
    by_cases hc1 : elabBs.length < 32
    · rw [ite_eq_left hc1] at hElabParse; cases hElabParse
    rw [ite_eq_right hc1] at hElabParse
    by_cases hc2 : (rdWord elabBs 0 != elabAigMagic || rdWord elabBs 1 != elabAigVersion) = true
    · rw [ite_eq_left hc2] at hElabParse; cases hElabParse
    rw [ite_eq_right hc2] at hElabParse; dsimp only at hElabParse
    by_cases hc3 : (elabBs.length != 4 * elabAigTotalWords (rdWord elabBs 2) (rdWord elabBs 3)
        (rdWord elabBs 4) (rdWord elabBs 5) (rdWord elabBs 6) (rdWord elabBs 7) ||
        decide (rdWord elabBs 3 + rdWord elabBs 4 + 1 + rdWord elabBs 6 > elabAigMaxVar)) = true
    · rw [ite_eq_left hc3] at hElabParse; cases hElabParse
    rw [ite_eq_right hc3] at hElabParse
    exact (Option.some.inj hElabParse).symm
  have hMDef : m =
      { nPi := rdWord mapBs 2, nFlop := rdWord mapBs 3
      , nConnPo := rdWord mapBs 4, nAnd := rdWord mapBs 5
      , piMap := Array.ofFn (n := rdWord mapBs 2) fun i => rd32At mapBs (4 * (offEmapPi + i.val))
      , flopMap := Array.ofFn (n := rdWord mapBs 3) fun u =>
          rd32At mapBs (4 * (offEmapFlop (rdWord mapBs 2) + u.val))
      , poMap := Array.ofFn (n := rdWord mapBs 4) fun j =>
          rdWord mapBs (offEmapPo (rdWord mapBs 2) (rdWord mapBs 3) + j.val)
      , gateMap := Array.ofFn (n := rdWord mapBs 5) fun k =>
          rd32At mapBs
            (4 * (offEmapGate (rdWord mapBs 2) (rdWord mapBs 3) (rdWord mapBs 4) + k.val)) } := by
    unfold parseElabToMiterMap at hMapParse
    by_cases hc1 : mapBs.length < 24
    · rw [ite_eq_left hc1] at hMapParse; cases hMapParse
    rw [ite_eq_right hc1] at hMapParse
    by_cases hc2 : (rdWord mapBs 0 != emapMagic || rdWord mapBs 1 != emapVersion) = true
    · rw [ite_eq_left hc2] at hMapParse; cases hMapParse
    rw [ite_eq_right hc2] at hMapParse; dsimp only at hMapParse
    by_cases hc3 : (mapBs.length != 4 * emapTotalWords (rdWord mapBs 2) (rdWord mapBs 3)
        (rdWord mapBs 4) (rdWord mapBs 5)) = true
    · rw [ite_eq_left hc3] at hMapParse; cases hMapParse
    rw [ite_eq_right hc3] at hMapParse
    exact (Option.some.inj hMapParse).symm
  have hElabDims :
      w.numNets = rdWord elabBs 2 ∧ w.nPi = rdWord elabBs 3 ∧ w.nFlop = rdWord elabBs 4 ∧
      w.nPo = rdWord elabBs 5 ∧ w.nAnd = rdWord elabBs 6 ∧ w.nOp = rdWord elabBs 7 := by
    rw [hWDef]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hMapDims :
      m.nPi = rdWord mapBs 2 ∧ m.nFlop = rdWord mapBs 3 ∧
      m.nConnPo = rdWord mapBs 4 ∧ m.nAnd = rdWord mapBs 5 := by
    rw [hMDef]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hOrigNPi : rdWord origBs 2 = origProb.orig.A := by
    unfold rdWord; rw [rd32At_eq_rdU32At (by omega)]; exact hLay.nPi_eq
  have hOrigNGates : rdWord origBs 3 = origProb.orig.nodes.size := by
    unfold rdWord; rw [rd32At_eq_rdU32At (by omega)]; exact hLay.nGates_eq
  have hOrigNOut : rdWord origBs 4 = origProb.outs.length := by
    unfold rdWord; rw [rd32At_eq_rdU32At (by omega)]; exact hLay.nOut_eq
  simp only [Bool.or_eq_true, bne_iff_ne] at hMapSz
  have hPiEq : m.nPi = w.nPi := by
    rw [hMapDims.1, hElabDims.2.1]
    exact Classical.byContradiction fun hne => hMapSz (Or.inl (Or.inl (Or.inl (Or.inr hne))))
  have hFlEq : m.nFlop = w.nFlop := by
    rw [hMapDims.2.1, hElabDims.2.2.1]
    exact Classical.byContradiction fun hne => hMapSz (Or.inl (Or.inl (Or.inr hne)))
  have hAndEq : m.nAnd = w.nAnd := by
    rw [hMapDims.2.2.2, hElabDims.2.2.2.2.1]
    exact Classical.byContradiction fun hne => hMapSz (Or.inl (Or.inr hne))
  have hOutEq : m.nConnPo + w.nFlop = origProb.outs.length := by
    rw [hMapDims.2.2.1, hElabDims.2.2.1, ← hOrigNOut]
    exact Classical.byContradiction fun hne => hMapSz (Or.inr hne)
  refine ⟨hPiEq, hFlEq, hAndEq, hOutEq, fun origEnv => ?_⟩
  simp only [Bool.and_eq_true] at hChk
  obtain ⟨⟨⟨hBounds, hGates⟩, hPos⟩, hNexts⟩ := hChk
  unfold checkEmapBoundsSection at hBounds
  simp only [Bool.and_eq_true] at hBounds
  obtain ⟨⟨_hPiBd, _hFlBd⟩, hPoBd⟩ := hBounds
  have hWAndsSz : w.ands.size = w.nAnd := by rw [hWDef]; simp
  have hWAnds : ∀ k (hk : k < w.nAnd),
      w.ands[k]'(by rw [hWAndsSz]; exact hk) =
      (rd32At elabBs (4 * (offAnds + 2 * k)), rd32At elabBs (4 * (offAnds + 2 * k + 1))) := by
    intro k hk; subst hWDef; simp
  have hWFlopNext : ∀ u (hu : u < w.nFlop),
      (w.flopNextLits.getD u 0).toNat =
        rdWord elabBs (offFlop w.nAnd w.numNets w.nPi + 3 * u + 2) := by
    intro u hu; subst hWDef; simp [Array.getD, hu]; rfl
  have hWPoLit : ∀ p (hp : p < w.nPo),
      (w.poLits.getD p 0).toNat =
        rdWord elabBs (offPo w.nAnd w.numNets w.nPi w.nFlop + 2 * p + 1) := by
    intro p hp; subst hWDef; simp [Array.getD, hp]; rfl
  have hMPi : ∀ i (hi : i < w.nPi),
      (m.piMap.getD i 0xFFFFFFFF).toNat = rdWord mapBs (offEmapPi + i) := by
    intro i hi
    have hi' : i < rdWord mapBs 2 := by rw [← hMapDims.1, hPiEq]; exact hi
    rw [hMDef]; simp [Array.getD, hi']; rfl
  have hMFlop : ∀ u (hu : u < w.nFlop),
      (m.flopMap.getD u 0).toNat = rdWord mapBs (offEmapFlop w.nPi + u) := by
    intro u hu
    have hu' : u < rdWord mapBs 3 := by rw [← hMapDims.2.1, hFlEq]; exact hu
    have hPiM : rdWord mapBs 2 = w.nPi := by rw [← hMapDims.1, hPiEq]
    rw [hMDef]; simp [Array.getD, hu', hPiM]; rfl
  have hMPo : ∀ j (hj : j < m.nConnPo),
      m.poMap.getD j 0 = rdWord mapBs (offEmapPo w.nPi w.nFlop + j) := by
    intro j hj
    have hj' : j < rdWord mapBs 4 := by rw [← hMapDims.2.2.1]; exact hj
    have hPiM : rdWord mapBs 2 = w.nPi := by rw [← hMapDims.1, hPiEq]
    have hFlM : rdWord mapBs 3 = w.nFlop := by rw [← hMapDims.2.1, hFlEq]
    rw [hMDef]; simp [Array.getD, hj', hPiM, hFlM]
  let origBase := 2 * (origProb.orig.A + 1)
  let maxOrigLit := origBase + 2 * origProb.orig.nodes.size
  have hEvenMax : maxOrigLit % 2 = 0 := by unfold maxOrigLit origBase; omega
  have hMaxOrigLt32 : maxOrigLit < 2 ^ 32 := by
    have := hLay.orig_bd; unfold maxOrigLit origBase cecMaxNodes at *; omega
  have hMaxOrigLtDead : maxOrigLit < emapDead := by
    have := hLay.orig_bd; unfold maxOrigLit origBase emapDead cecMaxNodes at *; omega
  let oGate := offEmapGate w.nPi w.nFlop m.nConnPo
  let wPiEnv : Bits w.nPi := fun i =>
    let ml := m.piMap.getD i.val 0xFFFFFFFF
    if ml == 0xFFFFFFFF then false else origProb.orig.evalLit origEnv ml
  let wFlopEnv : Bits w.nFlop := fun u =>
    origProb.orig.evalLit origEnv (m.flopMap.getD u.val 0)
  let ρW := encodeEnvRaw w.nPi w.nFlop wPiEnv wFlopEnv
  have hNodeSound : ∀ v,
      let r := remapElabLitWords mapBs w.nPi w.nFlop oGate w.nAnd (2 * v)
      r < maxOrigLit →
      origProb.orig.evalLit origEnv (UInt32.ofNat r) = w.toAig.evalNode ρW v := by
    intro v
    exact Nat.strongRecOn (motive := fun v =>
        let r := remapElabLitWords mapBs w.nPi w.nFlop oGate w.nAnd (2 * v)
        r < maxOrigLit →
        origProb.orig.evalLit origEnv (UInt32.ofNat r) = w.toAig.evalNode ρW v) v
      fun v ih hr => by
      by_cases hv0 : v = 0
      · subst hv0
        have hr0 : remapElabLitWords mapBs w.nPi w.nFlop oGate w.nAnd 0 = 0 := rfl
        rw [hr0, evalLit_ofNat_zero, Aig.evalNode_zero]
      · have hvPos : 1 ≤ v := by omega
        have hNotLt2 : ¬ (2 * v < 2) := by omega
        have hDiv : (2 * v) >>> 1 = v := by simp [Nat.shiftRight_eq_div_pow]
        have hMod : (2 * v) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
        by_cases hvPi : v ≤ w.nPi
        · have hRem : remapElabLitWords mapBs w.nPi w.nFlop oGate w.nAnd (2 * v) =
              if rdWord mapBs (offEmapPi + (v - 1)) == emapDead then emapDead
              else rdWord mapBs (offEmapPi + (v - 1)) := by
            unfold remapElabLitWords; simp [hNotLt2, hDiv, hMod, hvPi]
          rw [hRem] at hr ⊢
          have hNotDead : rdWord mapBs (offEmapPi + (v - 1)) ≠ emapDead := by
            intro hd; rw [hd] at hr; simp [emapDead] at hr; omega
          simp only [beq_false_of_ne hNotDead, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          rw [Aig.evalNode_atom w.toAig ρW hvPos (by simp [ElabAigWire.toAig]; omega)]
          have hRho : ρW v = wPiEnv ⟨v - 1, by omega⟩ := by
            unfold ρW encodeEnvRaw
            simp [beq_false_of_ne hv0, show v - 1 < w.nPi by omega]
          rw [hRho]; dsimp only [wPiEnv]
          have hM := hMPi (v - 1) (by omega)
          have hNeU : (m.piMap.getD (v - 1) 0xFFFFFFFF == 0xFFFFFFFF) = false := by
            apply beq_false_of_ne; intro hEq
            have := congrArg UInt32.toNat hEq; rw [hM] at this; exact hNotDead this
          simp only [hNeU, Bool.false_eq_true, ↓reduceIte]
          exact evalLit_ofNat_eq_of_toNat hM
        · by_cases hvFl : v ≤ w.nPi + w.nFlop
          · have hRem : remapElabLitWords mapBs w.nPi w.nFlop oGate w.nAnd (2 * v) =
                if rdWord mapBs (offEmapFlop w.nPi + (v - w.nPi - 1)) == emapDead then emapDead
                else rdWord mapBs (offEmapFlop w.nPi + (v - w.nPi - 1)) := by
              unfold remapElabLitWords; simp [hNotLt2, hDiv, hMod, hvPi, hvFl]
            rw [hRem] at hr ⊢
            have hNotDead : rdWord mapBs (offEmapFlop w.nPi + (v - w.nPi - 1)) ≠ emapDead := by
              intro hd; rw [hd] at hr; simp [emapDead] at hr; omega
            simp only [beq_false_of_ne hNotDead, Bool.false_eq_true, ↓reduceIte] at hr ⊢
            rw [Aig.evalNode_atom w.toAig ρW hvPos (by simp [ElabAigWire.toAig]; omega)]
            have hRho : ρW v = wFlopEnv ⟨v - 1 - w.nPi, by omega⟩ := by
              unfold ρW encodeEnvRaw
              simp [beq_false_of_ne hv0, show ¬ (v - 1 < w.nPi) by omega,
                    show v - 1 - w.nPi < w.nFlop by omega]
            rw [hRho]; dsimp only [wFlopEnv]
            rw [show v - 1 - w.nPi = v - w.nPi - 1 by omega]
            exact evalLit_ofNat_eq_of_toNat (hMFlop (v - w.nPi - 1) (by omega))
          · let k := v - (w.nPi + w.nFlop + 1)
            by_cases hkLt : k < w.nAnd
            · have hRem : remapElabLitWords mapBs w.nPi w.nFlop oGate w.nAnd (2 * v) =
                  if rdWord mapBs (oGate + k) == emapDead then emapDead
                  else rdWord mapBs (oGate + k) := by
                unfold remapElabLitWords; simp [hNotLt2, hDiv, hMod, hvPi, hvFl, k, hkLt]
              rw [hRem] at hr ⊢
              have hNotDead : rdWord mapBs (oGate + k) ≠ emapDead := by
                intro hd; rw [hd] at hr; simp [emapDead] at hr; omega
              simp only [beq_false_of_ne hNotDead, Bool.false_eq_true, ↓reduceIte] at hr ⊢
              have hGk := allRange_iff.mp hGates k (by rw [← hElabDims.2.2.2.2.1]; exact hkLt)
              have hOGEq : offEmapGate (rdWord elabBs 3) (rdWord elabBs 4) (rdWord mapBs 4) =
                  oGate := by
                simp [oGate, hElabDims.2.1, hElabDims.2.2.1, hMapDims.2.2.1]
              rw [hOGEq, ← hElabDims.2.1, ← hElabDims.2.2.1, ← hElabDims.2.2.2.2.1,
                  hOrigNPi, hOrigNGates] at hGk
              have hr' : ¬ (rdWord mapBs (oGate + k) ≥
                  2 * (origProb.orig.A + 1) + 2 * origProb.orig.nodes.size) := by
                unfold maxOrigLit origBase at hr; omega
              simp only [beq_false_of_ne hNotDead, Bool.false_eq_true, ↓reduceIte,
                hr', Bool.and_eq_true, decide_eq_true_eq] at hGk
              obtain ⟨⟨hLaLt, hLbLt⟩, hAndOk⟩ := hGk
              rw [checkCec2AndEqWords_sound hOrigParse
                    (Nat.lt_trans hr hMaxOrigLt32) (Nat.lt_trans hLaLt hMaxOrigLt32)
                    (Nat.lt_trans hLbLt hMaxOrigLt32) hAndOk origEnv]
              have hvEq : v = w.toAig.A + 1 + k := by simp only [ElabAigWire.toAig, k]; omega
              have hKAnds : k < w.toAig.nodes.size := by
                change k < w.ands.size; rw [hWAndsSz]; exact hkLt
              rw [hvEq, Aig.evalNode_gate hElabWf ρW hKAnds]
              have hWAnd := hWAnds k hkLt
              have hWFk := hElabWf k hKAnds
              have hA_eq : (w.toAig.nodes[k]'hKAnds).1.toNat = rdWord elabBs (offAnds + 2 * k) := by
                have h1 : w.toAig.nodes[k]'hKAnds = w.ands[k]'(by rw [hWAndsSz]; exact hkLt) := rfl
                rw [h1, hWAnd]; rfl
              have hB_eq : (w.toAig.nodes[k]'hKAnds).2.toNat =
                  rdWord elabBs (offAnds + 2 * k + 1) := by
                have h1 : w.toAig.nodes[k]'hKAnds = w.ands[k]'(by rw [hWAndsSz]; exact hkLt) := rfl
                rw [h1, hWAnd]; rfl
              rw [← hA_eq] at hLaLt ⊢
              rw [← hB_eq] at hLbLt ⊢
              rw [evalLit_remap_of_node hEvenMax hMaxOrigLt32 hMaxOrigLtDead _
                    (ih _ (by omega)) hLaLt,
                  evalLit_remap_of_node hEvenMax hMaxOrigLt32 hMaxOrigLtDead _
                    (ih _ (by omega)) hLbLt]
            · have hRem :
                  remapElabLitWords mapBs w.nPi w.nFlop oGate w.nAnd (2 * v) = emapDead := by
                unfold remapElabLitWords; simp [hNotLt2, hDiv, hvPi, hvFl, k, hkLt]
              rw [hRem] at hr; omega
  refine ⟨fun j => ?_, fun u => ?_⟩
  · have hPj := allRange_iff.mp hPos j.val (by rw [← hMapDims.2.2.1]; exact j.isLt)
    have hPoB := allRange_iff.mp hPoBd j.val (by rw [← hMapDims.2.2.1]; exact j.isLt)
    simp only [decide_eq_true_eq] at hPoB
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPj
    rw [← hElabDims.2.1, ← hElabDims.2.2.1, ← hElabDims.2.2.2.1] at hPoB
    rw [← hElabDims.1, ← hElabDims.2.1, ← hElabDims.2.2.1, ← hElabDims.2.2.2.2.1,
        ← hMapDims.2.2.1, hOrigNPi, hOrigNGates] at hPj
    have hPoIdxEq : m.poMap.getD j.val 0 = rdWord mapBs (offEmapPo w.nPi w.nFlop + j.val) :=
      hMPo j.val j.isLt
    have hPoIdxLt : m.poMap.getD j.val 0 < w.nPo := by rw [hPoIdxEq]; exact hPoB
    have hWPL := hWPoLit (m.poMap.getD j.val 0) hPoIdxLt
    have hJLtOut : j.val < origProb.outs.length := by omega
    have hOutR : (origProb.outs.getD j.val (0, 0)).2.toNat =
        rdWord origBs (offCec2Outs origProb.orig.nodes.size + 2 * j.val + 1) := by
      have hget : (origProb.outs.getD j.val (0, 0)).2 =
          rdU32At origBs (20 + 8 * origProb.orig.nodes.size + 8 * j.val + 4) := by
        have hg : origProb.outs.getD j.val (0, 0) = origProb.outs[j.val]'hJLtOut := by
          simp [List.getD_eq_getElem?_getD, hJLtOut]
        rw [hg, hLay.outs_eq j.val hJLtOut]
      rw [hget]; unfold rdWord offCec2Outs
      rw [show 20 + 8 * origProb.orig.nodes.size + 8 * j.val + 4 =
            4 * (5 + 2 * origProb.orig.nodes.size + 2 * j.val + 1) by omega,
          ← rd32At_eq_rdU32At (by omega)]
    dsimp only [elabWireSiliconStep]
    rw [← evalLit_ofNat_eq_of_toNat hOutR, ← hPj.2, ← hPoIdxEq, ← hWPL]
    exact evalLit_remap_of_node hEvenMax hMaxOrigLt32 hMaxOrigLtDead _
      (hNodeSound _) (by rw [hWPL, hPoIdxEq]; exact hPj.1)
  · have hNu := allRange_iff.mp hNexts u.val (by rw [← hElabDims.2.2.1]; exact u.isLt)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hNu
    rw [← hElabDims.1, ← hElabDims.2.1, ← hElabDims.2.2.1, ← hElabDims.2.2.2.2.1,
        ← hMapDims.2.2.1, hOrigNPi, hOrigNGates] at hNu
    have hWFL := hWFlopNext u.val u.isLt
    have hULtOut : m.nConnPo + u.val < origProb.outs.length := by omega
    have hOutR : (origProb.outs.getD (m.nConnPo + u.val) (0, 0)).2.toNat =
        rdWord origBs (offCec2Outs origProb.orig.nodes.size + 2 * m.nConnPo + 2 * u.val + 1) := by
      have hget : (origProb.outs.getD (m.nConnPo + u.val) (0, 0)).2 =
          rdU32At origBs (20 + 8 * origProb.orig.nodes.size + 8 * (m.nConnPo + u.val) + 4) := by
        have hg : origProb.outs.getD (m.nConnPo + u.val) (0, 0) =
            origProb.outs[m.nConnPo + u.val]'hULtOut := by
          simp [List.getD_eq_getElem?_getD, hULtOut]
        rw [hg, hLay.outs_eq (m.nConnPo + u.val) hULtOut]
      rw [hget]; unfold rdWord offCec2Outs
      rw [show 20 + 8 * origProb.orig.nodes.size + 8 * (m.nConnPo + u.val) + 4 =
            4 * (5 + 2 * origProb.orig.nodes.size + 2 * m.nConnPo + 2 * u.val + 1) by omega,
          ← rd32At_eq_rdU32At (by omega)]
    dsimp only [elabWireSiliconStep]
    rw [← evalLit_ofNat_eq_of_toNat hOutR, ← hNu.2, ← hWFL]
    exact evalLit_remap_of_node hEvenMax hMaxOrigLt32 hMaxOrigLtDead _
      (hNodeSound _) (by rw [hWFL]; exact hNu.1)

#assert_std3 checkCec2AndEqWords_sound
#assert_std3 elabWire_eq_origProb_right

end

end LeanQbe.T.Examples.Cec.ElabAigNative
