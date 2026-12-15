/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Spec
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Spec

/-!
# Pure Wire Specification for Modular `W2AG` → `CEC2` Left-Miter
(`Quartz.Backend.WordAigNative.ModSpec`)

Pure-Lean (`<= std3`, `0` QBE/WP/ISA/FastInterp/Kissat/Attest/ModularFlatten imports) wire
layout and raw witness predicates for `check_mod_word_miter(pkg, cec, wit) -> {0, 1}`:
- `w2agMagicRaw` (`0x47413257`), `w2agVersionRaw` (`1`), `mww1Magic` (`0x3157574D`).
- `CecBufWf`, `CecTopoWfRaw`, `MwwBufWf`, `W2agOpsSpan`, `PkgTableOkRaw`, `ModOpWitOk`,
  `FrameOpsWitOk`, `FrameWitOk`, `RootIoOkRaw`, and `ModWordMiterRawOk`.
- Semantic soundness against `ModularFlatten.ModWordPkg` and `QSeqModule.stepFn` lives in
  `WordAigNative.ModSound`, keeping `Cert` and `NativeWordAig` (`LeanQbeAmd64Core`) 100%
  `Kissat`-free!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. `MWW1` Witness Wire Format & Byte-Offset Helpers -/

/-- Little-endian `"MWW1"` magic (`0x3157574D`). -/
@[expose] def mww1Magic : UInt32 := 0x3157574D
/-- Little-endian `"W2AG"` magic (`0x47413257`, defeq to `ModularFlatten.w2agMagic`). -/
@[expose] def w2agMagicRaw : UInt32 := 0x47413257
/-- `W2AG` wire version (`1`, defeq to `ModularFlatten.w2agVersion`). -/
@[expose] def w2agVersionRaw : UInt32 := 1

/-- Byte size of one self-delimiting `W2AG` v1 `ModWordOp` given its `(tag, p0)`. -/
@[expose] def w2agOpBytes (tag p0 : Nat) : Nat :=
  if tag = 0 then 12 + 4 * ((p0 + 31) / 32)
  else if tag = 1 then 12
  else if (2 ≤ tag ∧ tag ≤ 7) ∨ (11 ≤ tag ∧ tag ≤ 13) ∨ (16 ≤ tag ∧ tag ≤ 18) then 16
  else if tag ≤ 20 then 20
  else 0

theorem w2agOpBytes_eq_0 (p0 : Nat) : w2agOpBytes 0 p0 = 12 + 4 * ((p0 + 31) / 32) := rfl

theorem w2agOpBytes_eq_1 (p0 : Nat) : w2agOpBytes 1 p0 = 12 := rfl

theorem w2agOpBytes_eq_16 {tag p0 : Nat}
    (h : (2 ≤ tag ∧ tag ≤ 7) ∨ (11 ≤ tag ∧ tag ≤ 13) ∨ (16 ≤ tag ∧ tag ≤ 18)) :
    w2agOpBytes tag p0 = 16 := by
  have h2 : 2 ≤ tag := h.elim And.left fun h =>
    h.elim (fun h => Nat.le_trans (by decide) h.1) (fun h => Nat.le_trans (by decide) h.1)
  unfold w2agOpBytes
  simp only [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two h2), Nat.ne_of_gt h2, h, ↓reduceIte]

theorem w2agOpBytes_eq_20 {tag p0 : Nat}
    (h1 : 1 < tag) (hle : tag ≤ 20)
    (h16 : ¬ ((2 ≤ tag ∧ tag ≤ 7) ∨ (11 ≤ tag ∧ tag ≤ 13) ∨ (16 ≤ tag ∧ tag ≤ 18))) :
    w2agOpBytes tag p0 = 20 := by
  unfold w2agOpBytes
  simp only [Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one h1), Nat.ne_of_gt h1, h16, hle, ↓reduceIte]

/-- `MWW1` section byte offsets given header counts. -/
@[expose] def mwwFnMetaOff : Nat := 40
@[expose] def mwwFrameMetaOff (nFns : Nat) : Nat := 40 + 8 * nFns
@[expose] def mwwSlotMetaOff (nFns nFrames : Nat) : Nat :=
  mwwFrameMetaOff nFns + 8 * nFrames
@[expose] def mwwSlotLitsOff (nFns nFrames nTotalSlots : Nat) : Nat :=
  mwwSlotMetaOff nFns nFrames + 12 * nTotalSlots
@[expose] def mwwAuxOff (nFns nFrames nTotalSlots nSlotLits : Nat) : Nat :=
  mwwSlotLitsOff nFns nFrames nTotalSlots + 4 * nSlotLits
@[expose] def mwwPoIdxOff (nFns nFrames nTotalSlots nSlotLits nAux : Nat) : Nat :=
  mwwAuxOff nFns nFrames nTotalSlots nSlotLits + 4 * nAux
@[expose] def mwwRmapOff (nFns nFrames nTotalSlots nSlotLits nAux nConnPo : Nat) : Nat :=
  mwwPoIdxOff nFns nFrames nTotalSlots nSlotLits nAux + 4 * nConnPo
@[expose] def mwwTotalBytes (nFns nFrames nTotalSlots nSlotLits nAux nConnPo nFlop : Nat) : Nat :=
  mwwRmapOff nFns nFrames nTotalSlots nSlotLits nAux nConnPo + 4 * nFlop

/-- Read slot `gSlot`'s `(litOff, width, auxOrChild)` from `MWW1` `witBs`. -/
@[expose] def mwwSlotLitOff (witBs : List UInt8) (nFns nFrames gSlot : Nat) : Nat :=
  (rdU32At witBs (mwwSlotMetaOff nFns nFrames + 12 * gSlot)).toNat

@[expose] def mwwSlotWidth (witBs : List UInt8) (nFns nFrames gSlot : Nat) : Nat :=
  (rdU32At witBs (mwwSlotMetaOff nFns nFrames + 12 * gSlot + 4)).toNat

@[expose] def mwwSlotAux (witBs : List UInt8) (nFns nFrames gSlot : Nat) : Nat :=
  (rdU32At witBs (mwwSlotMetaOff nFns nFrames + 12 * gSlot + 8)).toNat

/-- Read bit `j` of global slot `gSlot` from `MWW1` `slotLits`. -/
@[expose] def mwwSlotLit (witBs : List UInt8) (nFns nFrames nTotalSlots gSlot j : Nat) : UInt32 :=
  rdU32At witBs (mwwSlotLitsOff nFns nFrames nTotalSlots +
    4 * (mwwSlotLitOff witBs nFns nFrames gSlot + j))

/-- Read auxiliary literal `idx` from `MWW1` `auxLits`. -/
@[expose] def mwwAuxLit (witBs : List UInt8)
    (nFns nFrames nTotalSlots nSlotLits idx : Nat) : UInt32 :=
  rdU32At witBs (mwwAuxOff nFns nFrames nTotalSlots nSlotLits + 4 * idx)

/-- Read root input bit `k` literal from `witBs` (root frame `nFrames - 1`, local slot `0`). -/
@[expose] def mwwRootInLit (witBs : List UInt8) (k : Nat) : UInt32 :=
  let nFns := (rdU32At witBs 4).toNat
  let nFrames := (rdU32At witBs 8).toNat
  let nTotalSlots := (rdU32At witBs 12).toNat
  let rootBase := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFrames - 1) + 4)).toNat
  mwwSlotLit witBs nFns nFrames nTotalSlots rootBase k

/-- Read connected PO index `j` from `witBs`. -/
@[expose] def mwwPoIdxAt (witBs : List UInt8) (j : Nat) : Nat :=
  let nFns := (rdU32At witBs 4).toNat
  let nFrames := (rdU32At witBs 8).toNat
  let nTotalSlots := (rdU32At witBs 12).toNat
  let nSlotLits := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  (rdU32At witBs (mwwPoIdxOff nFns nFrames nTotalSlots nSlotLits nAux + 4 * j)).toNat

/-- Read flop `u`'s packed `(2 * gIdx + inv)` word from `witBs`. -/
@[expose] def mwwRmapWordAt (witBs : List UInt8) (u : Nat) : UInt32 :=
  let nFns := (rdU32At witBs 4).toNat
  let nFrames := (rdU32At witBs 8).toNat
  let nTotalSlots := (rdU32At witBs 12).toNat
  let nSlotLits := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  let nConnPo := (rdU32At witBs 24).toNat
  rdU32At witBs (mwwRmapOff nFns nFrames nTotalSlots nSlotLits nAux nConnPo + 4 * u)

/-! ## 3. Raw Statement, Call-Frame, & Root-I/O Witness Predicates -/

/-- Well-formed `CEC2` buffer predicate (header + exact length + bounds). -/
@[expose] def CecBufWf (cecBs : List UInt8) : Prop :=
  20 ≤ cecBs.length ∧
  cecBs.length ≤ 2 ^ 64 ∧
  rdU32At cecBs 0 = cec2Magic ∧
  rdU32At cecBs 4 = cec2Version ∧
  let nPi := (rdU32At cecBs 8).toNat
  let nG := (rdU32At cecBs 12).toNat
  let nO := (rdU32At cecBs 16).toNat
  nPi + 1 + nG < cecMaxNodes ∧
  1 ≤ nO ∧ nO ≤ cecMaxOut ∧
  cecBs.length = 20 + 8 * nG + 8 * nO

/-- `CEC2` topological acyclicity & output-pair literal bounds. -/
@[expose] def CecTopoWfRaw (cecBs : List UInt8) : Prop :=
  let nPi := (rdU32At cecBs 8).toNat
  let nG := (rdU32At cecBs 12).toNat
  let nO := (rdU32At cecBs 16).toNat
  (∀ i < nG,
    (rdU32At cecBs (20 + 8 * i) >>> 1).toNat < nPi + 1 + i ∧
    (rdU32At cecBs (20 + 8 * i + 4) >>> 1).toNat < nPi + 1 + i) ∧
  (∀ j < nO,
    (rdU32At cecBs (20 + 8 * nG + 8 * j) >>> 1).toNat < nPi + 1 + nG ∧
    (rdU32At cecBs (20 + 8 * nG + 8 * j + 4) >>> 1).toNat < nPi + 1 + nG)

/-- Well-formed `MWW1` witness header + exact length matching `pkgBs` & `cecBs`. -/
@[expose] def MwwBufWf (pkgBs cecBs witBs : List UInt8) : Prop :=
  12 ≤ pkgBs.length ∧ pkgBs.length ≤ 2 ^ 64 ∧
  rdU32At pkgBs 0 = w2agMagicRaw ∧ rdU32At pkgBs 4 = w2agVersionRaw ∧
  40 ≤ witBs.length ∧ witBs.length ≤ 2 ^ 64 ∧
  rdU32At witBs 0 = mww1Magic ∧
  let nFns := (rdU32At witBs 4).toNat
  let nFrames := (rdU32At witBs 8).toNat
  let nTotalSlots := (rdU32At witBs 12).toNat
  let nSlotLits := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  let nConnPo := (rdU32At witBs 24).toNat
  let nFlop := (rdU32At witBs 28).toNat
  (rdU32At pkgBs 8).toNat = nFns ∧
  1 ≤ nFns ∧ nFns < 0x1000000 ∧
  1 ≤ nFrames ∧ nFrames < 0x1000000 ∧
  nTotalSlots < 0x10000000 ∧
  nSlotLits < 0x20000000 ∧
  nAux < 0x20000000 ∧
  nConnPo + nFlop = (rdU32At cecBs 16).toNat ∧
  witBs.length = mwwTotalBytes nFns nFrames nTotalSlots nSlotLits nAux nConnPo nFlop

/-- Exact byte-offset step sequence of `k` `W2AG` ops starting at `opOff`, ending at `endOff`. -/
@[expose] def W2agOpsSpan (pkgBs : List UInt8) : Nat → Nat → Nat → Prop
  | 0, pos, endOff => pos = endOff
  | k + 1, pos, endOff =>
      pos + 12 ≤ pkgBs.length ∧
      let tag := (rdU32At pkgBs pos).toNat
      let p0 := (rdU32At pkgBs (pos + 4)).toNat
      tag ≤ 20 ∧
      (tag = 0 → (rdU32At pkgBs (pos + 8)).toNat = (p0 + 31) / 32 ∧ p0 ≤ waMaxWidth) ∧
      let step := w2agOpBytes tag p0
      pos + step ≤ pkgBs.length ∧
      W2agOpsSpan pkgBs k (pos + step) endOff

/-- `fnMeta[0 .. nFns - 1]` partitions `pkgBs[12 .. pkgBs.length)` into `nFns` valid `W2AG`
`ModWordFn` records. -/
@[expose] def PkgTableOkRaw (pkgBs witBs : List UInt8) : Prop :=
  let nFns := (rdU32At witBs 4).toNat
  (rdU32At witBs mwwFnMetaOff).toNat = 12 ∧
  (rdU32At witBs (mwwFnMetaOff + 8 * (nFns - 1) + 4)).toNat = pkgBs.length ∧
  (∀ f < nFns,
    let fOff := (rdU32At witBs (mwwFnMetaOff + 8 * f)).toNat
    let fEnd := (rdU32At witBs (mwwFnMetaOff + 8 * f + 4)).toNat
    fOff + 16 ≤ fEnd ∧ fEnd ≤ pkgBs.length ∧
    (f + 1 < nFns → (rdU32At witBs (mwwFnMetaOff + 8 * (f + 1))).toNat = fEnd) ∧
    let inW := (rdU32At pkgBs fOff).toNat
    let outW := (rdU32At pkgBs (fOff + 4)).toNat
    let outSlot := (rdU32At pkgBs (fOff + 8)).toNat
    let nSt := (rdU32At pkgBs (fOff + 12)).toNat
    inW ≤ waMaxWidth ∧ outW ≤ waMaxWidth ∧ outSlot < 1 + nSt ∧
    W2agOpsSpan pkgBs nSt (fOff + 16) fEnd)

/-- Per-category witness check for `W2AG` const (`0`) and bitwise-not (`1`) ops. -/
@[expose] def ModOpConstNotOk (pkgBs witBs : List UInt8)
    (nFns nFrames nTotalSlots slotBase s opOff tag : Nat) : Prop :=
  let outW := mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s)
  let slLit (u j : Nat) := mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + u) j
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let sWidth (u : Nat) := mwwSlotWidth witBs nFns nFrames (slotBase + u)
  if tag = 0 then
    outW = p0 ∧ p1 = (p0 + 31) / 32 ∧
    ∀ j < p0, slLit (1 + s) j =
      if (((rdU32At pkgBs (opOff + 12 + 4 * (j / 32)) >>> UInt32.ofNat (j % 32)) &&& 1) != 0)
      then 1 else 0
  else
    outW = p0 ∧ p1 < 1 + s ∧ sWidth p1 = p0 ∧
    ∀ j < p0, slLit (1 + s) j = slLit p1 j ^^^ 1

/-- Per-category witness check for `W2AG` gate ops (`and`/`or`/`xor`/`add`/`sub`/`mul`,
tags `2..7`). -/
@[expose] def ModOpGateOk (g : Aig) (pkgBs witBs : List UInt8)
    (nFns nFrames nTotalSlots nSlotLits nAux slotBase s opOff tag : Nat) : Prop :=
  let gSlot := slotBase + 1 + s
  let outW := mwwSlotWidth witBs nFns nFrames gSlot
  let ax0 := mwwSlotAux witBs nFns nFrames gSlot
  let slLit (u j : Nat) := mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + u) j
  let axLit (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  let sWidth (u : Nat) := mwwSlotWidth witBs nFns nFrames (slotBase + u)
  if tag = 2 then
    outW = p0 ∧ p1 < 1 + s ∧ p2 < 1 + s ∧ sWidth p1 = p0 ∧ sWidth p2 = p0 ∧
    ∀ j < p0, CheckAndLit g (slLit (1 + s) j) (slLit p1 j) (slLit p2 j)
  else if tag = 3 then
    outW = p0 ∧ p1 < 1 + s ∧ p2 < 1 + s ∧ sWidth p1 = p0 ∧ sWidth p2 = p0 ∧
    ∀ j < p0, CheckOrLit g (slLit (1 + s) j) (slLit p1 j) (slLit p2 j)
  else if tag = 4 then
    outW = p0 ∧ p1 < 1 + s ∧ p2 < 1 + s ∧ sWidth p1 = p0 ∧ sWidth p2 = p0 ∧
    ax0 + 2 * p0 ≤ nAux ∧
    ∀ j < p0, CheckXorLit g (slLit (1 + s) j) (slLit p1 j) (slLit p2 j)
      (axLit (2 * j)) (axLit (2 * j + 1))
  else if tag ≤ 6 then
    let isSub := tag == 6
    outW = p0 ∧ p1 < 1 + s ∧ p2 < 1 + s ∧ sWidth p1 = p0 ∧ sWidth p2 = p0 ∧
    ax0 + 8 * p0 ≤ nAux ∧
    ∀ j < p0,
      let cin := if j = 0 then (if isSub then 1 else 0) else axLit (8 * (j - 1) + 7)
      let bj := if isSub then slLit p2 j ^^^ 1 else slLit p2 j
      CheckFaLit g (slLit (1 + s) j) (axLit (8 * j + 7)) (slLit p1 j) bj cin
        (axLit (8 * j)) (axLit (8 * j + 1)) (axLit (8 * j + 2))
        (axLit (8 * j + 3)) (axLit (8 * j + 4)) (axLit (8 * j + 5)) (axLit (8 * j + 6))
  else
    outW = p0 ∧ p1 < 1 + s ∧ p2 < 1 + s ∧ sWidth p1 = p0 ∧ sWidth p2 = p0 ∧
    (0 < p0 →
      ax0 + 3 * p0 + 12 * p0 * (p0 - 1) ≤ nAux ∧
      (∀ j < p0, CheckIteLit g (axLit j) (slLit p2 0) (slLit p1 j) 0
        (axLit (p0 + 2 * j)) (axLit (p0 + 2 * j + 1))) ∧
      (∀ k, 1 ≤ k → k < p0 →
        let base := 3 * p0 + 12 * p0 * (k - 1)
        let prevAcc (j : Nat) :=
          if k = 1 then axLit j else axLit (3 * p0 + 12 * p0 * (k - 2) + 3 * p0 + j)
        (∀ j < p0, CheckIteLit g (axLit (base + j)) (slLit p2 k)
          (if k ≤ j then slLit p1 (j - k) else 0) 0
          (axLit (base + p0 + 2 * j)) (axLit (base + p0 + 2 * j + 1))) ∧
        (∀ j < p0,
          let cin := if j = 0 then 0 else axLit (base + 4 * p0 + 8 * (j - 1) + 7)
          CheckFaLit g (axLit (base + 3 * p0 + j)) (axLit (base + 4 * p0 + 8 * j + 7))
            (prevAcc j) (axLit (base + j)) cin
            (axLit (base + 4 * p0 + 8 * j)) (axLit (base + 4 * p0 + 8 * j + 1))
            (axLit (base + 4 * p0 + 8 * j + 2)) (axLit (base + 4 * p0 + 8 * j + 3))
            (axLit (base + 4 * p0 + 8 * j + 4)) (axLit (base + 4 * p0 + 8 * j + 5))
            (axLit (base + 4 * p0 + 8 * j + 6)))) ∧
      (∀ j < p0, slLit (1 + s) j =
        if p0 = 1 then axLit j
        else axLit (3 * p0 + 12 * p0 * (p0 - 2) + 3 * p0 + j)))

/-- Per-category witness check for `W2AG` shift & compare ops (tags `8..13`). -/
@[expose] def ModOpShiftCmpOk (g : Aig) (pkgBs witBs : List UInt8)
    (nFns nFrames nTotalSlots nSlotLits nAux slotBase s opOff tag : Nat) : Prop :=
  let gSlot := slotBase + 1 + s
  let outW := mwwSlotWidth witBs nFns nFrames gSlot
  let ax0 := mwwSlotAux witBs nFns nFrames gSlot
  let slLit (u j : Nat) := mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + u) j
  let axLit (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  let p3 := (rdU32At pkgBs (opOff + 16)).toNat
  let sWidth (u : Nat) := mwwSlotWidth witBs nFns nFrames (slotBase + u)
  if tag ≤ 10 then
    let kind := tag - 8
    outW = p0 ∧ p0 < 2 ^ 24 ∧ p1 < 2 ^ 24 ∧
    p2 < 1 + s ∧ p3 < 1 + s ∧ sWidth p2 = p0 ∧ sWidth p3 = p1 ∧
    ax0 + 3 * p1 * p0 ≤ nAux ∧
    (∀ p < p1, ∀ j < p0,
      let prevLit (idx : Nat) :=
        if p = 0 then slLit p2 idx else axLit (3 * p0 * (p - 1) + idx)
      CheckIteLit g (axLit (3 * p0 * p + j)) (slLit p3 p)
        (shiftBitLit kind p0 (if p < 24 then 2 ^ p else p0) prevLit j)
        (prevLit j)
        (axLit (3 * p0 * p + p0 + 2 * j)) (axLit (3 * p0 * p + p0 + 2 * j + 1))) ∧
    (∀ j < p0, slLit (1 + s) j =
      if p1 = 0 then slLit p2 j else axLit (3 * p0 * (p1 - 1) + j))
  else if tag = 11 then
    outW = 1 ∧ p1 < 1 + s ∧ p2 < 1 + s ∧ sWidth p1 = p0 ∧ sWidth p2 = p0 ∧
    ax0 + 4 * p0 ≤ nAux ∧
    (∀ j < p0,
      let accPrev := if j = 0 then 1 else axLit (4 * (j - 1) + 3)
      CheckXorLit g (axLit (4 * j + 2)) (slLit p1 j) (slLit p2 j)
        (axLit (4 * j)) (axLit (4 * j + 1)) ∧
      CheckAndLit g (axLit (4 * j + 3)) accPrev (axLit (4 * j + 2) ^^^ 1)) ∧
    slLit (1 + s) 0 = (if p0 = 0 then 1 else axLit (4 * (p0 - 1) + 3))
  else
    let isSlt := tag == 13
    outW = 1 ∧ p1 < 1 + s ∧ p2 < 1 + s ∧ sWidth p1 = p0 ∧ sWidth p2 = p0 ∧
    ax0 + 9 * p0 ≤ nAux ∧
    (∀ j < p0,
      let flip := isSlt && (j == p0 - 1)
      let al := if flip then slLit p1 j ^^^ 1 else slLit p1 j
      let bl := (if flip then slLit p2 j ^^^ 1 else slLit p2 j) ^^^ 1
      let cin := if j = 0 then 1 else axLit (9 * (j - 1) + 8)
      CheckFaLit g (axLit (9 * j + 7)) (axLit (9 * j + 8)) al bl cin
        (axLit (9 * j)) (axLit (9 * j + 1)) (axLit (9 * j + 2))
        (axLit (9 * j + 3)) (axLit (9 * j + 4)) (axLit (9 * j + 5)) (axLit (9 * j + 6))) ∧
    slLit (1 + s) 0 = (if p0 = 0 then 0 else axLit (9 * (p0 - 1) + 8) ^^^ 1)

/-- Per-category witness check for `W2AG` wire & mux ops (tags `14..19`). -/
@[expose] def ModOpWireHiOk (g : Aig) (pkgBs witBs : List UInt8)
    (nFns nFrames nTotalSlots nSlotLits nAux slotBase s opOff tag : Nat) : Prop :=
  let gSlot := slotBase + 1 + s
  let outW := mwwSlotWidth witBs nFns nFrames gSlot
  let ax0 := mwwSlotAux witBs nFns nFrames gSlot
  let slLit (u j : Nat) := mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + u) j
  let axLit (k : Nat) := mwwAuxLit witBs nFns nFrames nTotalSlots nSlotLits (ax0 + k)
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  let p3 := (rdU32At pkgBs (opOff + 16)).toNat
  let sWidth (u : Nat) := mwwSlotWidth witBs nFns nFrames (slotBase + u)
  if tag = 14 then
    outW = p2 ∧ p3 < 1 + s ∧ sWidth p3 = p0 ∧
    ∀ j < p2, slLit (1 + s) j = if p1 + j < p0 then slLit p3 (p1 + j) else 0
  else if tag = 15 then
    outW = p0 + p1 ∧ p2 < 1 + s ∧ p3 < 1 + s ∧ sWidth p2 = p0 ∧ sWidth p3 = p1 ∧
    ∀ j < p0 + p1, slLit (1 + s) j = if j < p1 then slLit p3 j else slLit p2 (j - p1)
  else if tag = 16 then
    outW = p1 ∧ p2 < 1 + s ∧ sWidth p2 = p0 ∧
    ∀ j < p1, slLit (1 + s) j = if j < p0 then slLit p2 j else 0
  else if tag = 17 then
    outW = p1 ∧ p2 < 1 + s ∧ sWidth p2 = p0 ∧
    ∀ j < p1, slLit (1 + s) j =
      if j < p0 then slLit p2 j else if 0 < p0 then slLit p2 (p0 - 1) else 0
  else if tag = 18 then
    outW = p0 * p1 ∧ p2 < 1 + s ∧ sWidth p2 = p0 ∧
    ∀ j < p0 * p1, slLit (1 + s) j = if 0 < p0 then slLit p2 (j % p0) else 0
  else
    outW = p0 ∧ p1 < 1 + s ∧ p2 < 1 + s ∧ p3 < 1 + s ∧
    sWidth p1 = 1 ∧ sWidth p2 = p0 ∧ sWidth p3 = p0 ∧
    ax0 + 2 * p0 ≤ nAux ∧
    ∀ j < p0, CheckIteLit g (slLit (1 + s) j) (slLit p1 0) (slLit p2 j) (slLit p3 j)
      (axLit (2 * j)) (axLit (2 * j + 1))

/-- Per-category witness check for `W2AG` call ops (tag `20`). -/
@[expose] def ModOpCallOk (pkgBs witBs : List UInt8)
    (nFns nFrames nTotalSlots fnIdx fr slotBase s opOff : Nat) : Prop :=
  let gSlot := slotBase + 1 + s
  let outW := mwwSlotWidth witBs nFns nFrames gSlot
  let ax0 := mwwSlotAux witBs nFns nFrames gSlot
  let slLit (u j : Nat) := mwwSlotLit witBs nFns nFrames nTotalSlots (slotBase + u) j
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat
  let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat
  let p3 := (rdU32At pkgBs (opOff + 16)).toNat
  let sWidth (u : Nat) := mwwSlotWidth witBs nFns nFrames (slotBase + u)
  p0 < fnIdx ∧ ax0 < fr ∧
  (rdU32At witBs (mwwFrameMetaOff nFns + 8 * ax0)).toNat = p0 ∧
  let cBase := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * ax0 + 4)).toNat
  let cFnOff := (rdU32At witBs (mwwFnMetaOff + 8 * p0)).toNat
  let cInW := (rdU32At pkgBs cFnOff).toNat
  let cOutW := (rdU32At pkgBs (cFnOff + 4)).toNat
  let cOutSlot := (rdU32At pkgBs (cFnOff + 8)).toNat
  cInW = p1 ∧ cOutW = p2 ∧ outW = p2 ∧
  p3 < 1 + s ∧ sWidth p3 = p1 ∧
  (∀ j < p1, mwwSlotLit witBs nFns nFrames nTotalSlots cBase j = slLit p3 j) ∧
  (∀ j < p2, slLit (1 + s) j =
    mwwSlotLit witBs nFns nFrames nTotalSlots (cBase + cOutSlot) j)

/-- Per-statement witness check for a `W2AG` op at `opOff` inside frame `fr` (`fnIdx`, `slotBase`,
statement `s`, output global slot `gSlot = slotBase + 1 + s`). -/
@[expose] def ModOpWitOk (g : Aig) (pkgBs witBs : List UInt8)
    (nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase s opOff : Nat) : Prop :=
  let gSlot := slotBase + 1 + s
  let outOff := mwwSlotLitOff witBs nFns nFrames gSlot
  let outW := mwwSlotWidth witBs nFns nFrames gSlot
  let tag := (rdU32At pkgBs opOff).toNat
  outOff + outW ≤ nSlotLits ∧ outW ≤ waMaxWidth ∧
  if tag ≤ 1 then
    ModOpConstNotOk pkgBs witBs nFns nFrames nTotalSlots slotBase s opOff tag
  else if tag ≤ 7 then
    ModOpGateOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux slotBase s opOff tag
  else if tag ≤ 13 then
    ModOpShiftCmpOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux slotBase s opOff tag
  else if tag ≤ 19 then
    ModOpWireHiOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux slotBase s opOff tag
  else if tag = 20 then
    ModOpCallOk pkgBs witBs nFns nFrames nTotalSlots fnIdx fr slotBase s opOff
  else False

/-- Inductive frame-statement walk matching `W2agOpsSpan` and `ModOpWitOk` at every stmt `s`. -/
@[expose] def FrameOpsWitOk (g : Aig) (pkgBs witBs : List UInt8)
    (nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase : Nat) :
    Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | k + 1, s, opOff =>
      ModOpWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase s opOff ∧
      let step := w2agOpBytes (rdU32At pkgBs opOff).toNat (rdU32At pkgBs (opOff + 4)).toNat
      FrameOpsWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
        k (s + 1) (opOff + step)

/-- One complete call frame `fr` is well-formed and all `nStmts` of `pkg.fns[fnIdx]` pass. -/
@[expose] def FrameWitOk (g : Aig) (pkgBs witBs : List UInt8)
    (nFns nFrames nTotalSlots nSlotLits nAux fr : Nat) : Prop :=
  let fnIdx := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * fr)).toNat
  let slotBase := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * fr + 4)).toNat
  fnIdx < nFns ∧
  let fOff := (rdU32At witBs (mwwFnMetaOff + 8 * fnIdx)).toNat
  let inW := (rdU32At pkgBs fOff).toNat
  let outW := (rdU32At pkgBs (fOff + 4)).toNat
  let outSlot := (rdU32At pkgBs (fOff + 8)).toNat
  let nSt := (rdU32At pkgBs (fOff + 12)).toNat
  slotBase + 1 + nSt ≤ nTotalSlots ∧
  mwwSlotWidth witBs nFns nFrames slotBase = inW ∧
  mwwSlotLitOff witBs nFns nFrames slotBase + inW ≤ nSlotLits ∧
  mwwSlotWidth witBs nFns nFrames (slotBase + outSlot) = outW ∧
  FrameOpsWitOk g pkgBs witBs nFns nFrames nTotalSlots nSlotLits nAux fnIdx fr slotBase
    nSt 0 (fOff + 16)

/-- Root frame & left-miter output binding check. -/
@[expose] def RootIoOkRaw (pkgBs cecBs witBs : List UInt8) : Prop :=
  let nFns := (rdU32At witBs 4).toNat
  let nFrames := (rdU32At witBs 8).toNat
  let nTotalSlots := (rdU32At witBs 12).toNat
  let nConnPo := (rdU32At witBs 24).toNat
  let nFlop := (rdU32At witBs 28).toNat
  let rootStateW := (rdU32At witBs 32).toNat
  let rootOutW := (rdU32At witBs 36).toNat
  let rootFnIdx := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFrames - 1))).toNat
  let rootBase := (rdU32At witBs (mwwFrameMetaOff nFns + 8 * (nFrames - 1) + 4)).toNat
  let rootFnOff := (rdU32At witBs (mwwFnMetaOff + 8 * (nFns - 1))).toNat
  let rootInW := (rdU32At pkgBs rootFnOff).toNat
  let rootFnOutW := (rdU32At pkgBs (rootFnOff + 4)).toNat
  let rootOutSlot := (rdU32At pkgBs (rootFnOff + 8)).toNat
  let nPi := (rdU32At cecBs 8).toNat
  let nG := (rdU32At cecBs 12).toNat
  rootFnIdx = nFns - 1 ∧
  rootFnOutW = rootStateW + rootOutW ∧
  mwwSlotWidth witBs nFns nFrames (rootBase + rootOutSlot) = rootFnOutW ∧
  (∀ k < rootInW, (mwwRootInLit witBs k >>> 1).toNat ≤ nPi) ∧
  (∀ j < nConnPo,
    let p := mwwPoIdxAt witBs j
    p < rootOutW ∧
    rdU32At cecBs (20 + 8 * nG + 8 * j) =
      mwwSlotLit witBs nFns nFrames nTotalSlots (rootBase + rootOutSlot) p) ∧
  (∀ u < nFlop,
    let w := mwwRmapWordAt witBs u
    let gIdx := (w >>> 1).toNat
    gIdx < rootStateW ∧
    rdU32At cecBs (20 + 8 * nG + 8 * (nConnPo + u)) =
      (mwwSlotLit witBs nFns nFrames nTotalSlots (rootBase + rootOutSlot) (rootOutW + gIdx)) ^^^
        (w &&& 1))

/-- Complete raw byte-level witness validity certified when `check_mod_word_miter` returns
`1#64` (bridged to semantic `ModWordMiterOk` & `QSeqModule.stepFn` in `WordAigNative.ModSound`). -/
@[expose] def ModWordMiterRawOk (pkgBs cecBs witBs : List UInt8) : Prop :=
  CecBufWf cecBs ∧
  CecTopoWfRaw cecBs ∧
  MwwBufWf pkgBs cecBs witBs ∧
  PkgTableOkRaw pkgBs witBs ∧
  (∀ (g : Aig),
    g.A = (rdU32At cecBs 8).toNat →
    ∀ (hSz : g.nodes.size = (rdU32At cecBs 12).toNat),
    (∀ i (hi : i < (rdU32At cecBs 12).toNat),
      g.nodes[i]'(by omega) = (rdU32At cecBs (20 + 8 * i), rdU32At cecBs (20 + 8 * i + 4))) →
    ∀ fr < (rdU32At witBs 8).toNat,
      FrameWitOk g pkgBs witBs (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
        (rdU32At witBs 12).toNat (rdU32At witBs 16).toNat (rdU32At witBs 20).toNat fr) ∧
  RootIoOkRaw pkgBs cecBs witBs

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
