/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Model
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.Aiger19Arisca
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode

/-!
# Unified AIGER 1.0/1.9 Binary & ASCII Parsers, `CEC2` Converters & `RMAP1` Builder
  (`Cec.Seq.AigerUnify`, Readiness R13 / `P1-01` Gap 7)

Consolidates all binary and ASCII AIGER 1.0/1.9 decoders, encoders, and converters:
1. **3-Parser Binary Consolidation (`parseAigerSeq`, `parseAiger19`, `Arisca.parseAig`)**:
   - `Arisca.Aig.CanWf` & `Arisca.Aig.toAigerSeq`: canonical inverse of `AigerSeq.toArisca`.
   - Exact bijection (`toAigerSeq_toArisca`, `toArisca_toAigerSeq`), 3-way parser equivalence
     (`binaryAiger_three_parsers_unify`), and `Arisca.parseAig` round-trip
     (`arisca_parseAig_encode_roundtrip`).
2. **Verified ASCII `.aag` 1.0/1.9 Parser & Unified `.aig`/`.aag` Dispatcher**:
   - `parseAag19`, `parseAnyAiger19WithPos`, `parseAnyAiger19`, and well-formedness theorems
     `parseAag19_wf` & `parseAnyAiger19_wf`.
3. **Verified `aig2cec2` Converters (`.aig`/`.aag` 1.0/1.9 Pair & Miter → `CEC2`)**:
   - `aigerPairToCecProb` / `aigerPairBytesToCec2` and `aigerMiterToCecProb` /
     `aigerMiterBytesToCec2` (replacing unverified `tools/cec/aig2cec2.py`), with `ProbWf`,
     `parseCecProb` round-trip, and `evalComb` equivalence proofs.
4. **Verified `aig_rmap_gen` Symbol-Table Decoder & `RMAP1` Builder**:
   - `parseAigerSymTable`, `parseAnyAiger19WithSyms`, `buildRMapVerified`, and
     `buildRMapBytesFromAiger` (replacing unverified `tools/cec/aig_rmap_gen.py`), with
     `buildRMapVerified_wf` (`rm.Wf I0 L0 L1`) and `parseRMap` round-trip proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Arisca

@[expose] public section

/-! ## 1. Consolidation of the 3 Binary AIGER Parsers -/

/-- Canonical combinational binary AIGER well-formedness on `Arisca.Aig` (`ands[j] = (r0, r1)`
with `r1 ≤ r0 < 2 * (I + 1 + j)`). -/
structure AriscaAigCanWf (ga : Arisca.Aig) : Prop where
  m_le : ga.M ≤ aigerMaxM
  m_eq : ga.M = ga.I + ga.ands.length
  outs_bd : ∀ o ∈ ga.outs, o ≤ 2 * ga.M + 1
  gates_wf : ∀ j (hj : j < ga.ands.length),
    ga.ands[j].1 / 2 < ga.I + 1 + j ∧
    ga.ands[j].2 / 2 < ga.I + 1 + j ∧
    ga.ands[j].2 ≤ ga.ands[j].1

/-- Canonical embedding of `Arisca.Aig` back into combinational `AigerSeq` (`L = 0`). -/
def _root_.LeanQbe.T.Examples.Arisca.Aig.toAigerSeq (ga : Arisca.Aig) : AigerSeq where
  I := ga.I
  L := 0
  O := ga.outs.length
  A := ga.ands.length
  latchNext := #[]
  latchReset := #[]
  outs := (ga.outs.map UInt32.ofNat).toArray
  ands := (ga.ands.map fun (r0, r1) => (UInt32.ofNat r1, UInt32.ofNat r0)).toArray

private theorem u32_lsr1_div2 (x : UInt32) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [UInt32.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow x.toNat 1

/-- Every well-formed combinational `AigerSeq` (`L = 0`) maps to a `AriscaAigCanWf` `Arisca.Aig`. -/
theorem toArisca_canWf {g : AigerSeq} (hwf : g.Wf) (hL : g.L = 0) :
    AriscaAigCanWf g.toArisca := by
  refine {
    m_le := hwf.m_le
    m_eq := ?_
    outs_bd := ?_
    gates_wf := ?_
  }
  · dsimp only [AigerSeq.toArisca, AigerSeq.M]
    rw [List.length_map, Array.length_toList, hwf.ands_sz, hL]; omega
  · intro o ho
    dsimp only [AigerSeq.toArisca] at ho ⊢
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hu)
    exact hwf.outs_bd j hj
  · intro j hj
    dsimp only [AigerSeq.toArisca] at hj ⊢
    rw [List.length_map, Array.length_toList] at hj
    have hget : (g.ands.toList.map fun (a, b) => (b.toNat, a.toNat))[j]'(by simp [hj]) =
        (g.ands[j].2.toNat, g.ands[j].1.toNat) := by
      simp
    rw [hget]
    have hw := hwf.ands_wf j hj
    rw [u32_lsr1_div2, u32_lsr1_div2, hL, Nat.add_zero] at hw
    exact ⟨hw.2.1, hw.1, hw.2.2⟩

/-- Every `AriscaAigCanWf` `Arisca.Aig` embeds into a well-formed combinational `AigerSeq`. -/
theorem toAigerSeq_wf {ga : Arisca.Aig} (hcw : AriscaAigCanWf ga) :
    ga.toAigerSeq.Wf := by
  have hM32 : 2 * ga.M + 1 < 2 ^ 32 := by
    have := hcw.m_le; unfold aigerMaxM at this; omega
  have hM_eq : ga.toAigerSeq.M = ga.M := by
    dsimp only [Arisca.Aig.toAigerSeq, AigerSeq.M]
    rw [hcw.m_eq]; omega
  refine {
    m_le := by rw [hM_eq]; exact hcw.m_le
    latchNext_sz := rfl
    latchReset_sz := rfl
    outs_sz := by simp [Arisca.Aig.toAigerSeq]
    ands_sz := by simp [Arisca.Aig.toAigerSeq]
    latchNext_bd := fun _ hi => by simp [Arisca.Aig.toAigerSeq] at hi
    outs_bd := ?_
    ands_wf := ?_
  }
  · intro j hj
    dsimp only [Arisca.Aig.toAigerSeq, AigerSeq.M] at hj ⊢
    rw [List.size_toArray, List.length_map] at hj
    have hget : ((ga.outs.map UInt32.ofNat).toArray)[j]'(by simp [hj]) =
        UInt32.ofNat ga.outs[j] := by simp
    rw [hget]
    have hm_eq := hcw.m_eq
    have ho_bd := hcw.outs_bd ga.outs[j] (List.getElem_mem hj)
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j hj
    dsimp only [Arisca.Aig.toAigerSeq] at hj ⊢
    rw [List.size_toArray, List.length_map] at hj
    have hget : ((ga.ands.map fun (r0, r1) => (UInt32.ofNat r1, UInt32.ofNat r0)).toArray)[j]'(by
        simp [hj]) = (UInt32.ofNat ga.ands[j].2, UInt32.ofNat ga.ands[j].1) := by
      simp
    rw [hget]
    have hg := hcw.gates_wf j hj
    have hm_eq := hcw.m_eq
    have hr0_32 : ga.ands[j].1 < 2 ^ 32 := by omega
    have hr1_32 : ga.ands[j].2 < 2 ^ 32 := by omega
    rw [u32_lsr1_div2, u32_lsr1_div2, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt hr1_32, Nat.mod_eq_of_lt hr0_32, Nat.add_zero]
    exact ⟨hg.2.1, hg.1, hg.2.2⟩

/-- Left inverse: `g.toArisca.toAigerSeq = g` for every well-formed combinational `AigerSeq`. -/
theorem toAigerSeq_toArisca {g : AigerSeq} (hwf : g.Wf) (hL : g.L = 0) :
    g.toArisca.toAigerSeq = g := by
  have hln : g.latchNext = #[] := Array.eq_empty_of_size_eq_zero (hwf.latchNext_sz.trans hL)
  have hlr : g.latchReset = #[] := Array.eq_empty_of_size_eq_zero (hwf.latchReset_sz.trans hL)
  have hout : ((g.outs.toList.map UInt32.toNat).map UInt32.ofNat).toArray = g.outs := by
    apply Array.toList_inj.mp
    simp [List.map_map, Function.comp_def, UInt32.ofNat_toNat]
  have hand : (((g.ands.toList.map fun (a, b) => (b.toNat, a.toNat)).map
      fun (r0, r1) => (UInt32.ofNat r1, UInt32.ofNat r0))).toArray = g.ands := by
    apply Array.toList_inj.mp
    simp [List.map_map, Function.comp_def, UInt32.ofNat_toNat]
  have hO : g.outs.toList.length = g.O := by simpa using hwf.outs_sz
  have hA : g.ands.toList.length = g.A := by simpa using hwf.ands_sz
  cases g with
  | mk I L O A lnxt lrst outs ands =>
    dsimp only [AigerSeq.toArisca, Arisca.Aig.toAigerSeq] at hL hln hlr hout hand hO hA ⊢
    simp only [List.length_map, hO, hA, hL, hln, hlr, hout, hand]

/-- Right inverse: `ga.toAigerSeq.toArisca = ga` for every `AriscaAigCanWf ga`. -/
theorem toArisca_toAigerSeq {ga : Arisca.Aig} (hcw : AriscaAigCanWf ga) :
    ga.toAigerSeq.toArisca = ga := by
  have hM32 : 2 * ga.M + 1 < 2 ^ 32 := by
    have := hcw.m_le; unfold aigerMaxM at this; omega
  have hout : (ga.outs.map UInt32.ofNat).map UInt32.toNat = ga.outs := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.length_map] at hj1
    simp only [List.getElem_map]
    have hbd := hcw.outs_bd ga.outs[j] (List.getElem_mem hj1)
    change (UInt32.ofNat ga.outs[j]).toNat = ga.outs[j]
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hand : ((ga.ands.map fun (r0, r1) => (UInt32.ofNat r1, UInt32.ofNat r0)).map
      fun (a, b) => (b.toNat, a.toNat)) = ga.ands := by
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.length_map] at hj1
    have hg := hcw.gates_wf j hj1
    have hm_eq := hcw.m_eq
    have hr0_32 : ga.ands[j].1 < 2 ^ 32 := by omega
    have hr1_32 : ga.ands[j].2 < 2 ^ 32 := by omega
    simp only [List.getElem_map]
    rcases hgj : ga.ands[j] with ⟨r0, r1⟩
    rw [hgj] at hr0_32 hr1_32
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hr0_32, Nat.mod_eq_of_lt hr1_32]
  cases ga with
  | mk m i outs gates =>
    dsimp only [Arisca.Aig.toAigerSeq, AigerSeq.toArisca, AigerSeq.M] at hout hand ⊢
    have hm : i + 0 + gates.length = m := by have := hcw.m_eq; dsimp only at this; omega
    simp only [hm, hout, hand]

/-- Exact 5-field equivalence between `parseAigerSeq` and `parseAiger19`. -/
theorem parseAigerSeq_iff_parseAiger19 {bs : List UInt8} {g : AigerSeq} :
    parseAigerSeq bs = some g ↔ parseAiger19 bs = some (Aiger19.ofSeq g) :=
  ⟨parseAiger19_of_parseAigerSeq, fun h19 => parseAigerSeq_of_parseAiger19 h19 rfl⟩

/-- Master 3-way binary AIGER parser consolidation theorem: any combinational (`L = 0`) 5-field
binary AIGER file accepted by `parseAigerSeq` is simultaneously accepted by `parseAiger19` and
`Arisca.parseAig`, with canonical `CanWf` and round-trip `g.toArisca.toAigerSeq = g`. -/
theorem binaryAiger_three_parsers_unify {bs : List UInt8} {g : AigerSeq}
    (hp : parseAigerSeq bs = some g) (hL : g.L = 0) :
    g.Wf ∧
    parseAiger19 bs = some (Aiger19.ofSeq g) ∧
    Arisca.parseAig (bs.map UInt8.toNat) = some g.toArisca ∧
    AriscaAigCanWf g.toArisca ∧
    g.toArisca.toAigerSeq = g := by
  have hwf := parseAigerSeq_wf hp
  exact ⟨hwf, parseAiger19_of_parseAigerSeq hp, parseAig_of_parseAigerSeq hp hL,
    toArisca_canWf hwf hL, toAigerSeq_toArisca hwf hL⟩

/-- Canonical binary AIGER encoder round-trip directly on `Arisca.Aig`. -/
theorem arisca_parseAig_encode_roundtrip {ga : Arisca.Aig} (hcw : AriscaAigCanWf ga)
    (hO : ga.outs.length < 2 ^ 32) :
    Arisca.parseAig ((encodeAigerSeq ga.toAigerSeq).map UInt8.toNat) = some ga := by
  have hwf := toAigerSeq_wf hcw
  have hp := arisca_parseAig_encodeAigerSeq hwf rfl hO
  rwa [toArisca_toAigerSeq hcw] at hp

/-! ## 2. Verified ASCII `.aag` 1.0/1.9 Parser & Unified `.aig`/`.aag` Dispatcher -/

/-- Parse mandatory 5-field ASCII header prefix `"aag M I L O A"`. -/
def parseAagHdrPrefix (bs : List UInt8) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let p1 ← parseCh bs 0 97
  let p2 ← parseCh bs p1 97
  let p3 ← parseCh bs p2 103
  let p4 ← parseCh bs p3 32
  let (m32, p5) ← parseDec bs p4
  let p6 ← parseCh bs p5 32
  let (i32, p7) ← parseDec bs p6
  let p8 ← parseCh bs p7 32
  let (l32, p9) ← parseDec bs p8
  let p10 ← parseCh bs p9 32
  let (o32, p11) ← parseDec bs p10
  let p12 ← parseCh bs p11 32
  let (a32, p13) ← parseDec bs p12
  some (m32.toNat, i32.toNat, l32.toNat, o32.toNat, a32.toNat, p13)

/-- Parse `"aag M I L O A[ B[ C[ J[ F]]]]\n"` header starting at byte 0. -/
def parseAagHdr19 (bs : List UInt8) : Option (AigerHdr19 × Nat) := do
  let (M, I, L, O, A, p13) ← parseAagHdrPrefix bs
  let (fields, p14) ← parseHdr19Tail bs p13 4 []
  if M ≤ aigerMaxM && M == I + L + A then
    some ({
      M := M
      I := I
      L := L
      O := O
      A := A
      B := fields.getD 0 0
      C := fields.getD 1 0
      J := fields.getD 2 0
      F := fields.getD 3 0
      nFields := 5 + fields.length
    }, p14)
  else
    none

/-- Structurally recursive parser for `rem` canonical `.aag` PI lines (`2*(idx+1)\n`). -/
def parseAagInputsGo (bs : List UInt8) : Nat → Nat → Nat → Option Nat
  | 0, _, pos => some pos
  | rem + 1, idx, pos => do
    let (lit, pos1) ← parseDec bs pos
    if lit.toNat == 2 * (idx + 1) then
      let pos2 ← parseCh bs pos1 10
      parseAagInputsGo bs rem (idx + 1) pos2
    else
      none

/-- Decode an explicit AIGER 1.9 latch reset literal (`0`, `1`, or `lhs = 2*(I+1+idx)`). -/
def decodeAagReset (lhs : Nat) (rst : UInt32) : Option LatchReset :=
  if rst == 0 then some .zero
  else if rst == 1 then some .one
  else if rst.toNat == lhs then some .undef
  else none

/-- Structurally recursive parser for `rem` canonical `.aag` latch lines
(`"<2*(I+1+idx)> <nxt>[ <rst>]\n"`). -/
def parseAagLatchesGo (bs : List UInt8) (I M : Nat) :
    Nat → Nat → Nat → Array UInt32 → Array LatchReset →
    Option (Array UInt32 × Array LatchReset × Nat)
  | 0, _, pos, accN, accR => some (accN, accR, pos)
  | rem + 1, idx, pos, accN, accR => do
    let (llit, pos1) ← parseDec bs pos
    let pos2 ← parseCh bs pos1 32
    let (nxt, pos3) ← parseDec bs pos2
    let lhs := 2 * (I + 1 + idx)
    if llit.toNat != lhs || 2 * M + 1 < nxt.toNat then
      none
    else if h : pos3 < bs.length then
      if bs[pos3] == 10 then
        parseAagLatchesGo bs I M rem (idx + 1) (pos3 + 1) (accN.push nxt) (accR.push .zero)
      else if bs[pos3] == 32 then do
        let (rst, pos4) ← parseDec bs (pos3 + 1)
        let pos5 ← parseCh bs pos4 10
        let r ← decodeAagReset lhs rst
        parseAagLatchesGo bs I M rem (idx + 1) pos5 (accN.push nxt) (accR.push r)
      else
        none
    else
      none

/-- Structurally recursive parser for justice literal lists from `sizes : List Nat`. -/
def parseJusticeLitsList (bs : List UInt8) (M : Nat) :
    List Nat → Nat → Array (Array UInt32) → Option (Array (Array UInt32) × Nat)
  | [], pos, acc => some (acc, pos)
  | sz :: rest, pos, acc => do
    let (lits, pos1) ← parseAigOutsAux bs M sz pos #[]
    parseJusticeLitsList bs M rest pos1 (acc.push lits)

/-- Structurally recursive parser for `rem` canonical `.aag` AND lines
(`"<2*(I+L+1+j)> <r0> <r1>\n"`), canonicalizing operand order `(min r0 r1, max r0 r1)`. -/
def parseAagAndsGo (bs : List UInt8) (I L : Nat) :
    Nat → Nat → Nat → Array (UInt32 × UInt32) → Option (Array (UInt32 × UInt32) × Nat)
  | 0, _, pos, acc => some (acc, pos)
  | rem + 1, j, pos, acc => do
    let (lhs, pos1) ← parseDec bs pos
    let pos2 ← parseCh bs pos1 32
    let (r0, pos3) ← parseDec bs pos2
    let pos4 ← parseCh bs pos3 32
    let (r1, pos5) ← parseDec bs pos4
    let pos6 ← parseCh bs pos5 10
    let bound := I + L + 1 + j
    if lhs.toNat == 2 * bound && (r0 >>> 1).toNat < bound && (r1 >>> 1).toNat < bound then
      let pair := if r1.toNat ≤ r0.toNat then (r1, r0) else (r0, r1)
      parseAagAndsGo bs I L rem (j + 1) pos6 (acc.push pair)
    else
      none

/-- Parse ASCII `.aag` 1.0/1.9 and return `(g, posAfterBody)`. -/
def parseAag19WithPos (bs : List UInt8) : Option (Aiger19 × Nat) := do
  let (hdr, p1) ← parseAagHdr19 bs
  let p2 ← parseAagInputsGo bs hdr.I 0 p1
  let (lnxt, lrst, p3) ← parseAagLatchesGo bs hdr.I hdr.M hdr.L 0 p2 #[] #[]
  let (outs, p4) ← parseAigOutsAux bs hdr.M hdr.O p3 #[]
  let (bad, p5) ← parseAigOutsAux bs hdr.M hdr.B p4 #[]
  let (cons, p6) ← parseAigOutsAux bs hdr.M hdr.C p5 #[]
  let (jSizes, p7) ← parseJusticeSizesAux bs hdr.J p6 #[]
  let (justice, p8) ← parseJusticeLitsList bs hdr.M jSizes.toList p7 #[]
  let (fair, p9) ← parseAigOutsAux bs hdr.M hdr.F p8 #[]
  let (ands, p10) ← parseAagAndsGo bs hdr.I hdr.L hdr.A 0 p9 #[]
  some ({
    base := {
      I := hdr.I
      L := hdr.L
      O := hdr.O
      A := hdr.A
      latchNext := lnxt
      latchReset := lrst
      outs := outs
      ands := ands
    }
    bad := bad
    cons := cons
    justice := justice
    fair := fair
    nFields := hdr.nFields
  }, p10)

/-- Parse ASCII `.aag` 1.0/1.9 into `Aiger19`. -/
def parseAag19 (bs : List UInt8) : Option Aiger19 :=
  (parseAag19WithPos bs).map Prod.fst

/-- Parse binary `.aig` 1.0/1.9 and return `(g, posAfterBody)` for symbol-table extraction. -/
def parseAiger19WithPos (bs : List UInt8) : Option (Aiger19 × Nat) := do
  let (hdr, p1) ← parseAigerHdr19 bs
  let (lnxt, lrst, p2) ← parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[]
  let (outs, p3) ← parseAigOutsAux bs hdr.M hdr.O p2 #[]
  let (bad, p4) ← parseLitSecAux bs hdr.M hdr.B p3 #[]
  let (cons, p5) ← parseLitSecAux bs hdr.M hdr.C p4 #[]
  let (jSizes, p6) ← parseJusticeSizesAux bs hdr.J p5 #[]
  let (justice, p7) ← parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[]
  let (fair, p8) ← parseLitSecAux bs hdr.M hdr.F p7 #[]
  let (ands, p9) ← parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[]
  some ({
    base := {
      I := hdr.I
      L := hdr.L
      O := hdr.O
      A := hdr.A
      latchNext := lnxt
      latchReset := lrst
      outs := outs
      ands := ands
    }
    bad := bad
    cons := cons
    justice := justice
    fair := fair
    nFields := hdr.nFields
  }, p9)

/-- Unified `.aig` / `.aag` 1.0/1.9 parser returning `(g, posAfterBody)`. -/
def parseAnyAiger19WithPos (bs : List UInt8) : Option (Aiger19 × Nat) :=
  match bs with
  | 97 :: 105 :: 103 :: _ => parseAiger19WithPos bs
  | 97 :: 97 :: 103 :: _ => parseAag19WithPos bs
  | _ => none

/-- Unified `.aig` / `.aag` 1.0/1.9 parser returning `Aiger19`. -/
def parseAnyAiger19 (bs : List UInt8) : Option Aiger19 :=
  (parseAnyAiger19WithPos bs).map Prod.fst

private theorem parseAagHdr19_wf {bs : List UInt8} {hdr : AigerHdr19} {p1 : Nat}
    (h : parseAagHdr19 bs = some (hdr, p1)) :
    hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A := by
  unfold parseAagHdr19 at h
  simp only [bind, Option.bind] at h
  rcases hpx : parseAagHdrPrefix bs with _ | ⟨M, I, L, O, A, p13⟩
  · simp [hpx] at h
  simp only [hpx] at h
  rcases h14 : parseHdr19Tail bs p13 4 [] with _ | ⟨fields, p14⟩
  · simp [h14] at h
  simp only [h14] at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨hc.1, hc.2⟩
  · simp at h

private theorem parseAigOutsAux_wf_loc {bs : List UInt8} {M k pos : Nat}
    {acc res : Array UInt32} {pos' : Nat}
    (h : parseAigOutsAux bs M k pos acc = some (res, pos'))
    (hbd : ∀ i (hi : i < acc.size), acc[i].toNat ≤ 2 * M + 1) :
    res.size = acc.size + k ∧ ∀ i (hi : i < res.size), res[i].toNat ≤ 2 * M + 1 := by
  induction k generalizing pos acc with
  | zero =>
    simp only [parseAigOutsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨rfl, hbd⟩
  | succ k ih =>
    unfold parseAigOutsAux at h
    rcases hd : parseDec bs pos with _ | ⟨lit, pos1⟩
    · simp [hd] at h
    simp only [hd] at h
    split at h
    · simp at h
    · next hleM =>
      rcases hc : parseCh bs pos1 10 with _ | pos2
      · simp [hc] at h
      simp only [hc] at h
      have hbd' : ∀ i (hi : i < (acc.push lit).size), (acc.push lit)[i].toNat ≤ 2 * M + 1 := by
        intro i hi
        simp only [Array.size_push] at hi
        rw [Array.getElem_push]
        split
        · exact hbd i (by assumption)
        · omega
      obtain ⟨hs, hb⟩ := ih h hbd'
      simp only [Array.size_push] at hs
      exact ⟨by omega, hb⟩

private theorem parseJusticeLitsList_wf {bs : List UInt8} {M : Nat} :
    ∀ (sizes : List Nat) (pos : Nat) (acc res : Array (Array UInt32)) (pos' : Nat),
      (∀ i (hi : i < acc.size) j (hj : j < acc[i].size), acc[i][j].toNat ≤ 2 * M + 1) →
      parseJusticeLitsList bs M sizes pos acc = some (res, pos') →
      ∀ i (hi : i < res.size) j (hj : j < res[i].size), res[i][j].toNat ≤ 2 * M + 1
  | [], pos, acc, res, pos', hacc, h => by
    simp only [parseJusticeLitsList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hacc
  | sz :: rest, pos, acc, res, pos', hacc, h => by
    unfold parseJusticeLitsList at h
    simp only [bind, Option.bind] at h
    rcases ho : parseAigOutsAux bs M sz pos #[] with _ | ⟨lits, pos1⟩
    · simp [ho] at h
    simp only [ho] at h
    obtain ⟨_, hlits⟩ := parseAigOutsAux_wf_loc ho (fun _ hi => by simp at hi)
    refine parseJusticeLitsList_wf rest pos1 (acc.push lits) res pos' ?_ h
    intro i hi j hj
    simp only [Array.size_push] at hi
    by_cases hlt : i < acc.size
    · have hge : (acc.push lits)[i] = acc[i] := Array.getElem_push_lt hlt
      simp only [hge] at hj ⊢
      exact hacc i hlt j hj
    · have heq : i = acc.size := by omega
      subst heq
      have hge : (acc.push lits)[acc.size] = lits := Array.getElem_push_eq
      simp only [hge] at hj ⊢
      exact hlits j hj

private theorem parseAagLatchesGo_wf {bs : List UInt8} {I M : Nat} :
    ∀ (rem idx pos : Nat) (accN resN : Array UInt32) (accR resR : Array LatchReset) (pos' : Nat),
      (∀ i (hi : i < accN.size), accN[i].toNat ≤ 2 * M + 1) →
      parseAagLatchesGo bs I M rem idx pos accN accR = some (resN, resR, pos') →
      resN.size = accN.size + rem ∧ resR.size = accR.size + rem ∧
      (∀ i (hi : i < resN.size), resN[i].toNat ≤ 2 * M + 1)
  | 0, _, pos, accN, resN, accR, resR, pos', hbd, h => by
    simp only [parseAagLatchesGo, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, _⟩
    exact ⟨rfl, rfl, hbd⟩
  | rem + 1, idx, pos, accN, resN, accR, resR, pos', hbd, h => by
    unfold parseAagLatchesGo at h
    simp only [bind, Option.bind] at h
    rcases hd1 : parseDec bs pos with _ | ⟨llit, pos1⟩
    · simp [hd1] at h
    simp only [hd1] at h
    rcases hc1 : parseCh bs pos1 32 with _ | pos2
    · simp [hc1] at h
    simp only [hc1] at h
    rcases hd2 : parseDec bs pos2 with _ | ⟨nxt, pos3⟩
    · simp [hd2] at h
    simp only [hd2] at h
    split at h
    · simp at h
    · next hcond =>
      have hnxt_bd : nxt.toNat ≤ 2 * M + 1 := by
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hcond
        omega
      have hpush_bd : ∀ i (hi : i < (accN.push nxt).size),
          (accN.push nxt)[i].toNat ≤ 2 * M + 1 := by
        intro i hi
        simp only [Array.size_push] at hi
        rw [Array.getElem_push]
        split
        · exact hbd i (by assumption)
        · exact hnxt_bd
      split at h
      · split at h
        · obtain ⟨h1, h2, h3⟩ := parseAagLatchesGo_wf rem (idx + 1) (pos3 + 1)
            (accN.push nxt) resN (accR.push .zero) resR pos' hpush_bd h
          simp only [Array.size_push] at h1 h2
          exact ⟨by omega, by omega, h3⟩
        · split at h
          · rcases hd3 : parseDec bs (pos3 + 1) with _ | ⟨rst, pos4⟩
            · simp [hd3] at h
            simp only [hd3] at h
            rcases hc2 : parseCh bs pos4 10 with _ | pos5
            · simp [hc2] at h
            simp only [hc2] at h
            rcases hr : decodeAagReset (2 * (I + 1 + idx)) rst with _ | r
            · simp [hr] at h
            simp only [hr] at h
            obtain ⟨h1, h2, h3⟩ := parseAagLatchesGo_wf rem (idx + 1) pos5
              (accN.push nxt) resN (accR.push r) resR pos' hpush_bd h
            simp only [Array.size_push] at h1 h2
            exact ⟨by omega, by omega, h3⟩
          · simp at h
      · simp at h

private theorem parseAagAndsGo_wf {bs : List UInt8} {I L : Nat} :
    ∀ (rem j pos : Nat) (acc res : Array (UInt32 × UInt32)) (pos' : Nat),
      acc.size = j →
      (∀ i (hi : i < acc.size),
        (acc[i].1 >>> 1).toNat < I + L + 1 + i ∧
        (acc[i].2 >>> 1).toNat < I + L + 1 + i ∧
        acc[i].1.toNat ≤ acc[i].2.toNat) →
      parseAagAndsGo bs I L rem j pos acc = some (res, pos') →
      res.size = j + rem ∧
      (∀ i (hi : i < res.size),
        (res[i].1 >>> 1).toNat < I + L + 1 + i ∧
        (res[i].2 >>> 1).toNat < I + L + 1 + i ∧
        res[i].1.toNat ≤ res[i].2.toNat)
  | 0, j, pos, acc, res, pos', hsz, hwf, h => by
    simp only [parseAagAndsGo, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨by omega, hwf⟩
  | rem + 1, j, pos, acc, res, pos', hsz, hwf, h => by
    unfold parseAagAndsGo at h
    simp only [bind, Option.bind] at h
    rcases hd1 : parseDec bs pos with _ | ⟨lhs, pos1⟩
    · simp [hd1] at h
    simp only [hd1] at h
    rcases hc1 : parseCh bs pos1 32 with _ | pos2
    · simp [hc1] at h
    simp only [hc1] at h
    rcases hd2 : parseDec bs pos2 with _ | ⟨r0, pos3⟩
    · simp [hd2] at h
    simp only [hd2] at h
    rcases hc2 : parseCh bs pos3 32 with _ | pos4
    · simp [hc2] at h
    simp only [hc2] at h
    rcases hd3 : parseDec bs pos4 with _ | ⟨r1, pos5⟩
    · simp [hd3] at h
    simp only [hd3] at h
    rcases hc3 : parseCh bs pos5 10 with _ | pos6
    · simp [hc3] at h
    simp only [hc3] at h
    split at h
    · next hok =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      let pair := if r1.toNat ≤ r0.toNat then (r1, r0) else (r0, r1)
      have hpair : (pair.1 >>> 1).toNat < I + L + 1 + j ∧
          (pair.2 >>> 1).toNat < I + L + 1 + j ∧
          pair.1.toNat ≤ pair.2.toNat := by
        dsimp only [pair]
        by_cases hle : r1.toNat ≤ r0.toNat
        · simp only [hle, ↓reduceIte]
          exact ⟨hok.2, hok.1.2, trivial⟩
        · simp only [hle, ↓reduceIte]
          exact ⟨hok.1.2, hok.2, Nat.le_of_not_le hle⟩
      obtain ⟨hsz', hwf'⟩ := parseAagAndsGo_wf rem (j + 1) pos6 (acc.push pair) res pos'
        (by simp [hsz])
        (fun i hi => by
          simp only [Array.size_push] at hi
          by_cases hlt : i < acc.size
          · rw [Array.getElem_push_lt hlt]
            exact hwf i hlt
          · have heq : i = acc.size := by omega
            subst heq
            rw [Array.getElem_push_eq, hsz]
            exact hpair)
        h
      exact ⟨by omega, hwf'⟩
    · simp at h

/-- Every `Aiger19` accepted by `parseAag19WithPos` satisfies `Aiger19.Wf`. -/
theorem parseAag19WithPos_wf {bs : List UInt8} {g : Aiger19} {pos : Nat}
    (h : parseAag19WithPos bs = some (g, pos)) : g.Wf := by
  unfold parseAag19WithPos at h
  simp only [bind, Option.bind] at h
  rcases hhdr : parseAagHdr19 bs with _ | ⟨hdr, p1⟩
  · simp [hhdr] at h
  simp only [hhdr] at h
  rcases hi : parseAagInputsGo bs hdr.I 0 p1 with _ | p2
  · simp [hi] at h
  simp only [hi] at h
  rcases hl : parseAagLatchesGo bs hdr.I hdr.M hdr.L 0 p2 #[] #[] with _ | ⟨lnxt, lrst, p3⟩
  · simp [hl] at h
  simp only [hl] at h
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p3 #[] with _ | ⟨outs, p4⟩
  · simp [ho] at h
  simp only [ho] at h
  rcases hb : parseAigOutsAux bs hdr.M hdr.B p4 #[] with _ | ⟨bad, p5⟩
  · simp [hb] at h
  simp only [hb] at h
  rcases hc : parseAigOutsAux bs hdr.M hdr.C p5 #[] with _ | ⟨cons, p6⟩
  · simp [hc] at h
  simp only [hc] at h
  rcases hjs : parseJusticeSizesAux bs hdr.J p6 #[] with _ | ⟨jSizes, p7⟩
  · simp [hjs] at h
  simp only [hjs] at h
  rcases hjl : parseJusticeLitsList bs hdr.M jSizes.toList p7 #[] with _ | ⟨justice, p8⟩
  · simp [hjl] at h
  simp only [hjl] at h
  rcases hf : parseAigOutsAux bs hdr.M hdr.F p8 #[] with _ | ⟨fair, p9⟩
  · simp [hf] at h
  simp only [hf] at h
  rcases ha : parseAagAndsGo bs hdr.I hdr.L hdr.A 0 p9 #[] with _ | ⟨ands, p10⟩
  · simp [ha] at h
  simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  obtain ⟨hm_le, hm_eq⟩ := parseAagHdr19_wf hhdr
  obtain ⟨hln_sz, hlr_sz, hln_bd⟩ :=
    parseAagLatchesGo_wf hdr.L 0 p2 #[] lnxt #[] lrst p3 (fun _ hx => by simp at hx) hl
  obtain ⟨ho_sz, ho_bd⟩ := parseAigOutsAux_wf_loc ho (fun _ hx => by simp at hx)
  obtain ⟨_, hb_bd⟩ := parseAigOutsAux_wf_loc hb (fun _ hx => by simp at hx)
  obtain ⟨_, hc_bd⟩ := parseAigOutsAux_wf_loc hc (fun _ hx => by simp at hx)
  have hjl_bd := parseJusticeLitsList_wf jSizes.toList p7 #[] justice p8
    (fun _ hx => by simp at hx) hjl
  obtain ⟨_, hf_bd⟩ := parseAigOutsAux_wf_loc hf (fun _ hx => by simp at hx)
  obtain ⟨ha_sz, ha_wf⟩ := parseAagAndsGo_wf hdr.A 0 p9 #[] ands p10 rfl
    (fun _ hx => by simp at hx) ha
  exact {
    base_wf := {
      m_le := by dsimp only [AigerSeq.M]; unfold aigerMaxM at hm_le; omega
      latchNext_sz := by simpa using hln_sz
      latchReset_sz := by simpa using hlr_sz
      outs_sz := by simpa using ho_sz
      ands_sz := by simpa using ha_sz
      latchNext_bd := fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using hln_bd i hlt
      outs_bd := fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using ho_bd i hlt
      ands_wf := ha_wf
    }
    bad_bd := fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using hb_bd i hlt
    cons_bd := fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using hc_bd i hlt
    justice_bd := fun i hlt j hj => by simpa [AigerSeq.M, ← hm_eq] using hjl_bd i hlt j hj
    fair_bd := fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using hf_bd i hlt
  }

/-- Every `Aiger19` accepted by `parseAag19` is well-formed (`g.Wf`). -/
theorem parseAag19_wf {bs : List UInt8} {g : Aiger19} (h : parseAag19 bs = some g) : g.Wf := by
  unfold parseAag19 at h
  rcases hp : parseAag19WithPos bs with _ | ⟨g', pos⟩
  · simp [hp] at h
  simp only [hp, Option.map_some, Option.some.injEq] at h
  subst h
  exact parseAag19WithPos_wf hp

/-- `parseAiger19WithPos` agrees identically with `parseAiger19` on its `Aiger19` component. -/
theorem parseAiger19_eq_withPos (bs : List UInt8) :
    parseAiger19 bs = (parseAiger19WithPos bs).map Prod.fst := by
  unfold parseAiger19 parseAiger19WithPos
  simp only [bind, Option.bind]
  cases parseAigerHdr19 bs <;> simp
  cases parseLatchesAux bs _ _ _ _ _ _ _ <;> simp
  cases parseAigOutsAux bs _ _ _ _ <;> simp
  cases parseLitSecAux bs _ _ _ _ <;> simp
  cases parseLitSecAux bs _ _ _ _ <;> simp
  cases parseJusticeSizesAux bs _ _ _ <;> simp
  cases parseJusticeLitsAux bs _ _ _ _ _ <;> simp
  cases parseLitSecAux bs _ _ _ _ <;> simp
  cases parseAigAndsAux bs _ _ _ _ _ _ <;> simp

/-- Every `Aiger19` accepted by `parseAnyAiger19WithPos` is well-formed (`g.Wf`). -/
theorem parseAnyAiger19WithPos_wf {bs : List UInt8} {g : Aiger19} {pos : Nat}
    (h : parseAnyAiger19WithPos bs = some (g, pos)) : g.Wf := by
  unfold parseAnyAiger19WithPos at h
  split at h
  · next tail =>
    have h19 : parseAiger19 (97 :: 105 :: 103 :: tail) = some g := by
      rw [parseAiger19_eq_withPos, h]; rfl
    exact parseAiger19_wf h19
  · exact parseAag19WithPos_wf h
  · simp at h

/-- Every `Aiger19` accepted by `parseAnyAiger19` (binary `.aig` or ASCII `.aag`) is well-formed. -/
theorem parseAnyAiger19_wf {bs : List UInt8} {g : Aiger19}
    (h : parseAnyAiger19 bs = some g) : g.Wf := by
  unfold parseAnyAiger19 at h
  rcases hp : parseAnyAiger19WithPos bs with _ | ⟨g', pos⟩
  · simp [hp] at h
  simp only [hp, Option.map_some, Option.some.injEq] at h
  subst h
  exact parseAnyAiger19WithPos_wf hp

private theorem parseCh_eq_at {bs : List UInt8} {pos pos' : Nat} {c : UInt8}
    (h : parseCh bs pos c = some pos') :
    ∃ hlt : pos < bs.length, bs[pos]'hlt = c ∧ pos' = pos + 1 := by
  unfold parseCh at h
  split at h
  · next hlt =>
    by_cases heq : bs[pos] = c
    · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hlt, heq, h.symm⟩
    · simp [beq_false_of_ne heq] at h
  · simp at h

/-- Conservativity: any binary AIGER 1.9 file accepted by `parseAiger19` is accepted identically
by `parseAnyAiger19`. -/
theorem parseAnyAiger19_of_parseAiger19 {bs : List UInt8} {g : Aiger19}
    (h : parseAiger19 bs = some g) : parseAnyAiger19 bs = some g := by
  have hfx : ∃ r, bs = 97 :: 105 :: 103 :: r := by
    have h0 := h
    unfold parseAiger19 parseAigerHdr19 parseAigerHdrPrefix at h0
    simp only [bind, Option.bind] at h0
    rcases hc0 : parseCh bs 0 97 with _ | p1; · simp [hc0] at h0
    simp only [hc0] at h0
    rcases hc1 : parseCh bs p1 105 with _ | p2; · simp [hc1] at h0
    simp only [hc1] at h0
    rcases hc2 : parseCh bs p2 103 with _ | p3; · simp [hc2] at h0
    obtain ⟨hlt0, hb0, rfl⟩ := parseCh_eq_at hc0
    obtain ⟨hlt1, hb1, rfl⟩ := parseCh_eq_at hc1
    obtain ⟨hlt2, hb2, _⟩ := parseCh_eq_at hc2
    rcases bs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
    · simp at hlt0
    · simp at hlt1
    · simp at hlt2
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
      subst hb0 hb1 hb2
      exact ⟨rest, rfl⟩
  obtain ⟨rest, rfl⟩ := hfx
  change (parseAiger19WithPos (97 :: 105 :: 103 :: rest)).map Prod.fst = some g
  rw [← parseAiger19_eq_withPos]
  exact h

/-! ## 3. Verified `aig2cec2` Converters (Pair & Single-Miter → `CEC2`) -/

/-- Canonical empty `RMap` for combinational (`L = 0`) equivalence checking. -/
def RMap.emptyComb : RMap where
  entries := #[]
  piConsts := []

/-- `RMap.emptyComb` is well-formed for every `(I0, 0, 0)`. -/
theorem RMap.emptyComb_wf (I0 : Nat) : RMap.emptyComb.Wf I0 0 0 where
  entries_sz := rfl
  entries_bd := fun _ hi => by simp [RMap.emptyComb] at hi
  pi_bd := fun _ hc => by simp [RMap.emptyComb] at hc
  pi_sorted := List.Pairwise.nil

/-- Constant combinational `AigerSeq` with `I` inputs and `O` constant-`invertOuts` outputs. -/
def constCombAiger (I O : Nat) (invertOuts : Bool) : AigerSeq where
  I := I
  L := 0
  O := O
  A := 0
  latchNext := #[]
  latchReset := #[]
  outs := Array.replicate O (if invertOuts then 1 else 0)
  ands := #[]

/-- `constCombAiger I O invertOuts` is well-formed whenever `I ≤ aigerMaxM`. -/
theorem constCombAiger_wf {I O : Nat} (hI : I ≤ aigerMaxM) (invertOuts : Bool) :
    (constCombAiger I O invertOuts).Wf where
  m_le := by dsimp only [constCombAiger, AigerSeq.M]; unfold aigerMaxM at hI; omega
  latchNext_sz := rfl
  latchReset_sz := rfl
  outs_sz := by simp [constCombAiger]
  ands_sz := rfl
  latchNext_bd := fun _ hi => by simp [constCombAiger] at hi
  outs_bd := fun j hj => by
    dsimp only [constCombAiger, AigerSeq.M] at hj ⊢
    rw [Array.getElem_replicate]
    cases invertOuts <;> simp <;> omega
  ands_wf := fun _ hi => by simp [constCombAiger] at hi

/-- `constCombAiger` evaluates every output to `invertOuts`. -/
theorem constCombAiger_evalComb (I O : Nat) (invertOuts : Bool) (iv : Nat → Bool) :
    (constCombAiger I O invertOuts).evalComb iv = List.replicate O invertOuts := by
  apply List.ext_getElem (by simp [AigerSeq.evalComb, constCombAiger])
  intro j hj1 hj2
  simp only [AigerSeq.evalComb, constCombAiger, List.length_ofFn] at hj1
  simp only [AigerSeq.evalComb, List.getElem_ofFn, List.getElem_replicate]
  have hget : (constCombAiger I O invertOuts).outs.getD j 0 =
      (if invertOuts then 1 else 0) := by
    have hj_sz : j < (Array.replicate O (if invertOuts then (1 : UInt32) else 0)).size := by
      simp [hj1]
    change (if h : j < (Array.replicate O (if invertOuts then (1 : UInt32) else 0)).size then
        (Array.replicate O (if invertOuts then (1 : UInt32) else 0))[j] else 0) = _
    simp only [hj_sz, ↓reduceDIte, Array.getElem_replicate]
  rw [hget]
  unfold AigerSeq.evalLit
  cases invertOuts
  · exact Aig.evalLit_zero _ _
  · exact Aig.evalLit_one _ _

/-- Convert a pair of combinational `Aiger19` circuits (`L = 0`, `C = 0`, `O ≥ 1`, `B/J/F` skipped)
into a `CecProb` (verified Lean replacement for `aig2cec2.py --aig0 ... --aig1 ...`). -/
def aigerPairToCecProb (g0 g1 : Aiger19) : Option CecProb :=
  if g0.base.L == 0 && g1.base.L == 0 && g0.cons.size == 0 && g1.cons.size == 0 &&
      decide (1 ≤ g0.base.O) && decide (1 ≤ g1.base.O) then
    buildStepMiterProb g0.base g1.base RMap.emptyComb
  else
    none

/-- Convert two `.aig`/`.aag` 1.0/1.9 byte buffers into canonical `CEC2` bytes. -/
def aigerPairBytesToCec2 (bs0 bs1 : List UInt8) : Option (List UInt8) := do
  let g0 ← parseAnyAiger19 bs0
  let g1 ← parseAnyAiger19 bs1
  let prob ← aigerPairToCecProb g0 g1
  some (encodeCecProbOf prob)

/-- Convert a single combinational `Aiger19` miter (`L = 0`, `C = 0`, `O ≥ 1`) into a `CecProb`
comparing all outputs against `invertOuts` (verified replacement for `aig2cec2.py --miter`). -/
def aigerMiterToCecProb (g : Aiger19) (invertOuts : Bool := false) : Option CecProb :=
  if g.base.L == 0 && g.cons.size == 0 && decide (1 ≤ g.base.O) then
    buildStepMiterProb g.base (constCombAiger g.base.I g.base.O invertOuts) RMap.emptyComb
  else
    none

/-- Convert a single `.aig`/`.aag` 1.0/1.9 miter byte buffer into canonical `CEC2` bytes. -/
def aigerMiterBytesToCec2 (bs : List UInt8) (invertOuts : Bool := false) :
    Option (List UInt8) := do
  let g ← parseAnyAiger19 bs
  let prob ← aigerMiterToCecProb g invertOuts
  some (encodeCecProbOf prob)

/-- `aigerPairToCecProb` produces a well-formed `CecProb` (`ProbWf`). -/
theorem aigerPairToCecProb_wf {g0 g1 : Aiger19} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    {p : CecProb} (hp : aigerPairToCecProb g0 g1 = some p) :
    g0.base.L = 0 ∧ g1.base.L = 0 ∧ g0.cons.size = 0 ∧ g1.cons.size = 0 ∧ ProbWf p := by
  unfold aigerPairToCecProb at hp
  split at hp
  · next hok =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    have hL0 : g0.base.L = 0 := hok.1.1.1.1.1
    have hL1 : g1.base.L = 0 := hok.1.1.1.1.2
    have hrm : RMap.emptyComb.Wf g0.base.I g0.base.L g1.base.L := by
      rw [hL0, hL1]; exact RMap.emptyComb_wf g0.base.I
    exact ⟨hL0, hL1, hok.1.1.1.2, hok.1.1.2,
      buildStepMiterProb_wf hwf0.base_wf hwf1.base_wf hrm hp⟩
  · simp at hp

/-- End-to-end soundness + `parseCecProb` round-trip for `aigerPairBytesToCec2`:
whenever `aigerPairBytesToCec2 bs0 bs1 = some cecBs`, `parseCecProb cecBs` succeeds, and
`MiterEquiv` implies combinational output equivalence on `(g0.base, g1.base)`. -/
theorem aigerPairBytesToCec2_sound {bs0 bs1 cecBs : List UInt8}
    (hconv : aigerPairBytesToCec2 bs0 bs1 = some cecBs) :
    ∃ (g0 g1 : Aiger19) (p : CecProb),
      parseAnyAiger19 bs0 = some g0 ∧
      parseAnyAiger19 bs1 = some g1 ∧
      parseCecProb cecBs = some p ∧
      ProbWf p ∧
      g0.base.L = 0 ∧ g1.base.L = 0 ∧ g0.cons.size = 0 ∧ g1.cons.size = 0 ∧
      (MiterEquiv p.toMiter →
        g0.base.I = g1.base.I ∧ g0.base.O = g1.base.O ∧
        ∀ iv : Nat → Bool, g0.base.evalComb iv = g1.base.evalComb iv) := by
  unfold aigerPairBytesToCec2 at hconv
  simp only [bind, Option.bind] at hconv
  rcases h0 : parseAnyAiger19 bs0 with _ | g0
  · simp [h0] at hconv
  simp only [h0] at hconv
  rcases h1 : parseAnyAiger19 bs1 with _ | g1
  · simp [h1] at hconv
  simp only [h1] at hconv
  rcases hp : aigerPairToCecProb g0 g1 with _ | p
  · simp [hp] at hconv
  simp only [hp, Option.some.injEq] at hconv
  subst hconv
  have hwf0 := parseAnyAiger19_wf h0
  have hwf1 := parseAnyAiger19_wf h1
  obtain ⟨hL0, hL1, hC0, hC1, hpwf⟩ := aigerPairToCecProb_wf hwf0 hwf1 hp
  unfold aigerPairToCecProb at hp
  split at hp
  · have hrm : RMap.emptyComb.Wf g0.base.I g0.base.L g1.base.L := by
      rw [hL0, hL1]; exact RMap.emptyComb_wf g0.base.I
    refine ⟨g0, g1, p, rfl, rfl, parseCecProb_encodeCecProbOf hpwf, hpwf,
      hL0, hL1, hC0, hC1, fun hm => ?_⟩
    exact aigPair_comb_equiv hwf0.base_wf hwf1.base_wf hrm hL0 hL1 rfl hp hm
  · simp at hp

/-- End-to-end soundness + `parseCecProb` round-trip for `aigerMiterBytesToCec2`:
`MiterEquiv` implies every output of `g.base` evaluates to `invertOuts` on all inputs. -/
theorem aigerMiterBytesToCec2_sound {bs cecBs : List UInt8} {invertOuts : Bool}
    (hconv : aigerMiterBytesToCec2 bs invertOuts = some cecBs) :
    ∃ (g : Aiger19) (p : CecProb),
      parseAnyAiger19 bs = some g ∧
      parseCecProb cecBs = some p ∧
      ProbWf p ∧
      g.base.L = 0 ∧ g.cons.size = 0 ∧
      (MiterEquiv p.toMiter →
        ∀ iv : Nat → Bool, g.base.evalComb iv = List.replicate g.base.O invertOuts) := by
  unfold aigerMiterBytesToCec2 at hconv
  simp only [bind, Option.bind] at hconv
  rcases hg : parseAnyAiger19 bs with _ | g
  · simp [hg] at hconv
  simp only [hg] at hconv
  rcases hp : aigerMiterToCecProb g invertOuts with _ | p
  · simp [hp] at hconv
  simp only [hp, Option.some.injEq] at hconv
  subst hconv
  have hwf := parseAnyAiger19_wf hg
  unfold aigerMiterToCecProb at hp
  split at hp
  · next hok =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    have hL : g.base.L = 0 := hok.1.1
    have hC : g.cons.size = 0 := hok.1.2
    have hI_le : g.base.I ≤ aigerMaxM := by
      have hm := hwf.base_wf.m_le; unfold AigerSeq.M at hm; unfold aigerMaxM; omega
    have hwfc := constCombAiger_wf (O := g.base.O) hI_le invertOuts
    have hrm :
        RMap.emptyComb.Wf g.base.I g.base.L (constCombAiger g.base.I g.base.O invertOuts).L := by
      rw [hL]; exact RMap.emptyComb_wf g.base.I
    have hpwf := buildStepMiterProb_wf hwf.base_wf hwfc hrm hp
    refine ⟨g, p, rfl, parseCecProb_encodeCecProbOf hpwf, hpwf, hL, hC, fun hm iv => ?_⟩
    have heq := (aigPair_comb_equiv hwf.base_wf hwfc hrm hL rfl rfl hp hm).2.2 iv
    rwa [constCombAiger_evalComb] at heq
  · simp at hp

/-! ## 4. Verified `aig_rmap_gen` Symbol-Table Decoder & `RMAP1` Builder -/

/-- Decoded AIGER symbol table (`i<idx> <name>`, `l<idx> <name>`, `o<idx> <name>`). -/
structure AigerSymTable where
  piNames : List (Nat × List UInt8)
  latchNames : List (Nat × List UInt8)
  poNames : List (Nat × List UInt8)
  deriving DecidableEq, Repr

/--Latch matching mode mirroring `aig_rmap_gen.py --match-mode`. -/
inductive RMapMatchMode where
  | auto
  | byName
  | byOrder
  deriving DecidableEq, Repr

/-- Scan bytes `[pos .. nl)` up to the next `'\n'` (or EOF), returning `(lineBytes, nextPos)`. -/
def scanLineGo (bs : List UInt8) : Nat → Nat → List UInt8 → List UInt8 × Nat
  | 0, pos, acc => (acc.reverse, pos)
  | fuel + 1, pos, acc =>
    if h : pos < bs.length then
      if bs[pos] == 10 then (acc.reverse, pos + 1)
      else scanLineGo bs fuel (pos + 1) (bs[pos] :: acc)
    else
      (acc.reverse, pos)

/-- Parse a single symbol-table line `"<i|l|o><idx> <name>"` (`name` non-empty). -/
def parseSymLine (line : List UInt8) : Option (UInt8 × Nat × List UInt8) :=
  match line with
  | [] => none
  | kind :: _ =>
    if kind == 105 || kind == 108 || kind == 111 then do
      let (idx, pos1) ← parseDec line 1
      let pos2 ← parseCh line pos1 32
      let name := line.drop pos2
      if name.isEmpty then none else some (kind, idx.toNat, name)
    else
      none

/-- Structurally recursive parser for AIGER symbol-table lines until EOF or `"c"`. -/
def parseAigerSymTableGo (bs : List UInt8) (I L O : Nat) :
    Nat → Nat → List (Nat × List UInt8) → List (Nat × List UInt8) → List (Nat × List UInt8) →
    Option AigerSymTable
  | 0, _, pis, lats, pos_ =>
    some { piNames := pis.reverse, latchNames := lats.reverse, poNames := pos_.reverse }
  | fuel + 1, pos, pis, lats, pos_ =>
    if pos ≥ bs.length then
      some { piNames := pis.reverse, latchNames := lats.reverse, poNames := pos_.reverse }
    else
      let (rawLine, nextPos) := scanLineGo bs (bs.length - pos) pos []
      let line :=
        match rawLine.reverse with
        | 13 :: revRest => revRest.reverse
        | _ => rawLine
      if line.isEmpty then
        parseAigerSymTableGo bs I L O fuel nextPos pis lats pos_
      else if line == [99] then
        some { piNames := pis.reverse, latchNames := lats.reverse, poNames := pos_.reverse }
      else
        match parseSymLine line with
        | none => none
        | some (kind, idx, name) =>
          if kind == 105 then
            if idx < I && !(pis.any fun p => p.1 == idx) then
              parseAigerSymTableGo bs I L O fuel nextPos ((idx, name) :: pis) lats pos_
            else none
          else if kind == 108 then
            if idx < L && !(lats.any fun p => p.1 == idx) then
              parseAigerSymTableGo bs I L O fuel nextPos pis ((idx, name) :: lats) pos_
            else none
          else
            if idx < O && !(pos_.any fun p => p.1 == idx) then
              parseAigerSymTableGo bs I L O fuel nextPos pis lats ((idx, name) :: pos_)
            else none

/-- Parse the AIGER symbol table starting at `posAfterBody`. -/
def parseAigerSymTable (bs : List UInt8) (pos I L O : Nat) : Option AigerSymTable :=
  parseAigerSymTableGo bs I L O (bs.length - pos + 1) pos [] [] []

/-- Parse `.aig` or `.aag` 1.0/1.9 together with its validated symbol table. -/
def parseAnyAiger19WithSyms (bs : List UInt8) : Option (Aiger19 × AigerSymTable) := do
  let (g, pos) ← parseAnyAiger19WithPos bs
  let syms ← parseAigerSymTable bs pos g.base.I g.base.L g.base.O
  some (g, syms)

/-- Check that symbol names in `tbl` are pairwise distinct (bijective index ↔ name). -/
def uniqueSymNames : List (Nat × List UInt8) → Bool
  | [] => true
  | (_, nm) :: rest => !(rest.any fun p => p.2 == nm) && uniqueSymNames rest

/-- Insert `(pi, b)` in strictly increasing PI order, rejecting conflicting duplicate values. -/
def insertPiConstSorted (pi : Nat) (b : Bool) :
    List (Nat × Bool) → Option (List (Nat × Bool))
  | [] => some [(pi, b)]
  | (p, v) :: rest =>
    if pi < p then some ((pi, b) :: (p, v) :: rest)
    else if pi == p then
      if b == v then some ((p, v) :: rest) else none
    else
      match insertPiConstSorted pi b rest with
      | none => none
      | some rest' => some ((p, v) :: rest')

/-- Fold and validate `piOverrides` (`< I0 ∧ < I1`, strictly increasing, conflict-free). -/
def buildPiConstsSorted (I0 I1 : Nat) :
    List (Nat × Bool) → List (Nat × Bool) → Option (List (Nat × Bool))
  | [], acc => some acc
  | (pi, b) :: rest, acc =>
    if pi < I0 && pi < I1 then
      match insertPiConstSorted pi b acc with
      | none => none
      | some acc' => buildPiConstsSorted I0 I1 rest acc'
    else
      none

/-- Validate latch overrides (`idx < L1`, non-conflicting, `.goldBit g _ → g < L0`). -/
def validateLatchOverrides (L0 L1 : Nat) :
    List (Nat × RMapEntry) → List (Nat × RMapEntry) → Option (List (Nat × RMapEntry))
  | [], acc => some acc
  | (idx, ent) :: rest, acc =>
    let entOk := match ent with | .goldBit g _ => decide (g < L0) | _ => true
    if idx < L1 && entOk then
      match acc.find? (fun p => p.1 == idx) with
      | some (_, prev) =>
        if prev == ent then validateLatchOverrides L0 L1 rest acc else none
      | none => validateLatchOverrides L0 L1 rest ((idx, ent) :: acc)
    else
      none

/-- Build the `L1` latch entries from validated overrides + name/order matching. -/
def buildLatchEntriesGo (L0 : Nat) (useNames allowFree : Bool)
    (goldSyms implSyms : List (Nat × List UInt8)) (ovs : List (Nat × RMapEntry)) :
    Nat → Nat → Array RMapEntry → Option (Array RMapEntry)
  | 0, _, acc => some acc
  | rem + 1, lIdx, acc =>
    match ovs.find? (fun p => p.1 == lIdx) with
    | some (_, ent) =>
      match ent with
      | .goldBit g inv =>
        if g < L0 then buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
            (lIdx + 1) (acc.push (.goldBit g inv))
        else none
      | .constVal v =>
        buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
          (lIdx + 1) (acc.push (.constVal v))
      | .free =>
        buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
          (lIdx + 1) (acc.push .free)
    | none =>
      if useNames then
        match implSyms.find? (fun p => p.1 == lIdx) with
        | none =>
          if allowFree then
            buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
              (lIdx + 1) (acc.push .free)
          else none
        | some (_, nm) =>
          match goldSyms.find? (fun p => p.2 == nm) with
          | some (gIdx, _) =>
            if gIdx < L0 then
              buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
                (lIdx + 1) (acc.push (.goldBit gIdx false))
            else none
          | none =>
            if allowFree then
              buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
                (lIdx + 1) (acc.push .free)
            else none
      else
        if lIdx < L0 then
          buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
            (lIdx + 1) (acc.push (.goldBit lIdx false))
        else if allowFree then
          buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem
            (lIdx + 1) (acc.push .free)
        else
          none

/-- Resolve whether `buildRMapVerified` matches latches by symbol name. -/
def rmapUseNames (mode : RMapMatchMode) (goldSyms implSyms : AigerSymTable) : Bool :=
  match mode with
  | .byName => true
  | .byOrder => false
  | .auto => !goldSyms.latchNames.isEmpty && !implSyms.latchNames.isEmpty

/-- Verified pure-Lean replacement for `aig_rmap_gen.py`'s `build_rmap`. -/
def buildRMapVerified (I0 L0 O0 I1 L1 O1 : Nat)
    (goldSyms implSyms : AigerSymTable)
    (mode : RMapMatchMode := .auto)
    (allowFreeImpl : Bool := false)
    (latchOverrides : List (Nat × RMapEntry) := [])
    (piOverrides : List (Nat × Bool) := []) : Option RMap :=
  if O0 == O1 && decide (L0 ≤ 0x7FFFFFFE) then
    let useNames := rmapUseNames mode goldSyms implSyms
    if useNames && (!uniqueSymNames goldSyms.latchNames || !uniqueSymNames implSyms.latchNames) then
      none
    else do
      let ovs ← validateLatchOverrides L0 L1 latchOverrides []
      let entries ← buildLatchEntriesGo L0 useNames allowFreeImpl
        goldSyms.latchNames implSyms.latchNames ovs L1 0 #[]
      let pcs ← buildPiConstsSorted I0 I1 piOverrides []
      some { entries := entries, piConsts := pcs }
  else
    none

/-- End-to-end verified `.aig`/`.aag` pair → `RMAP1` byte generator. -/
def buildRMapBytesFromAiger (bs0 bs1 : List UInt8)
    (mode : RMapMatchMode := .auto)
    (allowFreeImpl : Bool := false)
    (latchOverrides : List (Nat × RMapEntry) := [])
    (piOverrides : List (Nat × Bool) := []) : Option (List UInt8) := do
  let (g0, syms0) ← parseAnyAiger19WithSyms bs0
  let (g1, syms1) ← parseAnyAiger19WithSyms bs1
  if decide (g0.base.I ≤ 2 ^ 32) && decide (g1.base.L < 2 ^ 32) &&
      decide (piOverrides.length < 2 ^ 32) then
    let rm ← buildRMapVerified g0.base.I g0.base.L g0.base.O g1.base.I g1.base.L g1.base.O
      syms0 syms1 mode allowFreeImpl latchOverrides piOverrides
    some (encodeRMapFull rm)
  else
    none

private theorem insertPiConstSorted_mem {pi : Nat} {b : Bool} {xs ys : List (Nat × Bool)}
    (h : insertPiConstSorted pi b xs = some ys) :
    ∀ c ∈ ys, c = (pi, b) ∨ c ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    simp only [insertPiConstSorted, Option.some.injEq] at h
    subst h
    intro c hc; simp only [List.mem_singleton] at hc; exact Or.inl hc
  | cons hd tl ih =>
    rcases hd with ⟨p, v⟩
    unfold insertPiConstSorted at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr hmem
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h
          intro c hc; exact Or.inr hc
        · simp at h
      · rcases hi : insertPiConstSorted pi b tl with _ | tl'
        · simp [hi] at h
        simp only [hi, Option.some.injEq] at h; subst h
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ih hi c hmem with rfl | htl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ htl)

private theorem insertPiConstSorted_sorted {pi : Nat} {b : Bool} :
    ∀ {xs ys : List (Nat × Bool)},
      (xs.map Prod.fst).Pairwise (· < ·) →
      insertPiConstSorted pi b xs = some ys →
      (ys.map Prod.fst).Pairwise (· < ·) ∧ ys.length ≤ xs.length + 1
  | [], ys, _, h => by
    simp only [insertPiConstSorted, Option.some.injEq] at h
    subst h
    simp
  | (p, v) :: tl, ys, hpw, h => by
    rw [List.map_cons, List.pairwise_cons] at hpw
    unfold insertPiConstSorted at h
    by_cases hlt : pi < p
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨?_, by simp⟩
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, hpw.1, hpw.2⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact hlt
      · exact Nat.lt_trans hlt (hpw.1 x hxtl)
    · simp only [hlt, ↓reduceIte] at h
      by_cases heq : pi == p
      · simp only [heq, ↓reduceIte] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨List.pairwise_cons.mpr hpw, by simp⟩
        · simp at h
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        have hgt : p < pi := by simp only [beq_iff_eq] at heq; omega
        rcases hi : insertPiConstSorted pi b tl with _ | tl'
        · simp [hi] at h
        simp only [hi, Option.some.injEq] at h
        subst h
        obtain ⟨hpw', hlen'⟩ := insertPiConstSorted_sorted hpw.2 hi
        refine ⟨?_, by simp; omega⟩
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun x hx => ?_, hpw'⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        rcases insertPiConstSorted_mem hi c hc with rfl | hmem
        · exact hgt
        · exact hpw.1 c.1 (List.mem_map_of_mem hmem)

private theorem buildPiConstsSorted_wf {I0 I1 : Nat} :
    ∀ (ovs acc res : List (Nat × Bool)),
      (∀ c ∈ acc, c.1 < I0) →
      (acc.map Prod.fst).Pairwise (· < ·) →
      buildPiConstsSorted I0 I1 ovs acc = some res →
      (∀ c ∈ res, c.1 < I0) ∧ (res.map Prod.fst).Pairwise (· < ·) ∧
      res.length ≤ acc.length + ovs.length
  | [], acc, res, hbd, hpw, h => by
    simp only [buildPiConstsSorted, Option.some.injEq] at h
    subst h
    exact ⟨hbd, hpw, by simp⟩
  | (pi, b) :: rest, acc, res, hbd, hpw, h => by
    unfold buildPiConstsSorted at h
    split at h
    · next hok =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hi : insertPiConstSorted pi b acc with _ | acc'
      · simp [hi] at h
      simp only [hi] at h
      obtain ⟨hpw', hlen'⟩ := insertPiConstSorted_sorted hpw hi
      have hbd' : ∀ c ∈ acc', c.1 < I0 := by
        intro c hc
        rcases insertPiConstSorted_mem hi c hc with rfl | hmem
        · exact hok.1
        · exact hbd c hmem
      obtain ⟨r1, r2, r3⟩ := buildPiConstsSorted_wf rest acc' res hbd' hpw' h
      exact ⟨r1, r2, by simp only [List.length_cons]; omega⟩
    · simp at h

private theorem buildLatchEntriesGo_wf {L0 : Nat} {useNames allowFree : Bool}
    {goldSyms implSyms : List (Nat × List UInt8)} {ovs : List (Nat × RMapEntry)} :
    ∀ (rem lIdx : Nat) (acc res : Array RMapEntry),
      (∀ i (hi : i < acc.size), match acc[i] with | .goldBit idx _ => idx < L0 | _ => True) →
      buildLatchEntriesGo L0 useNames allowFree goldSyms implSyms ovs rem lIdx acc = some res →
      res.size = acc.size + rem ∧
      (∀ i (hi : i < res.size), match res[i] with | .goldBit idx _ => idx < L0 | _ => True)
  | 0, _, acc, res, hbd, h => by
    simp only [buildLatchEntriesGo, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hbd⟩
  | rem + 1, lIdx, acc, res, hbd, h => by
    have hpush : ∀ (e : RMapEntry),
        (match e with | .goldBit idx _ => idx < L0 | _ => True) →
        ∀ i (hi : i < (acc.push e).size),
          match (acc.push e)[i] with | .goldBit idx _ => idx < L0 | _ => True := by
      intro e he i hi
      simp only [Array.size_push] at hi
      by_cases hlt : i < acc.size
      · rw [Array.getElem_push_lt hlt]; exact hbd i hlt
      · have heq : i = acc.size := by omega
        subst heq; rw [Array.getElem_push_eq]; exact he
    unfold buildLatchEntriesGo at h
    rcases hf : ovs.find? (fun p => p.1 == lIdx) with _ | ⟨_, ent⟩
    · simp only [hf] at h
      by_cases hun : useNames = true
      · simp only [hun, ↓reduceIte] at h
        rcases hi : implSyms.find? (fun p => p.1 == lIdx) with _ | ⟨_, nm⟩
        · simp only [hi] at h
          split at h
          · obtain ⟨hs, hb⟩ := buildLatchEntriesGo_wf rem (lIdx + 1) (acc.push .free) res
              (hpush .free trivial) h
            simp only [Array.size_push] at hs
            exact ⟨by omega, hb⟩
          · simp at h
        · simp only [hi] at h
          rcases hg : goldSyms.find? (fun p => p.2 == nm) with _ | ⟨gIdx, _⟩
          · simp only [hg] at h
            split at h
            · obtain ⟨hs, hb⟩ := buildLatchEntriesGo_wf rem (lIdx + 1) (acc.push .free) res
                (hpush .free trivial) h
              simp only [Array.size_push] at hs
              exact ⟨by omega, hb⟩
            · simp at h
          · simp only [hg] at h
            split at h
            · next hlt =>
              obtain ⟨hs, hb⟩ := buildLatchEntriesGo_wf rem (lIdx + 1)
                (acc.push (.goldBit gIdx false)) res (hpush (.goldBit gIdx false) hlt) h
              simp only [Array.size_push] at hs
              exact ⟨by omega, hb⟩
            · simp at h
      · simp only [hun, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · next hlt =>
          obtain ⟨hs, hb⟩ := buildLatchEntriesGo_wf rem (lIdx + 1)
            (acc.push (.goldBit lIdx false)) res (hpush (.goldBit lIdx false) hlt) h
          simp only [Array.size_push] at hs
          exact ⟨by omega, hb⟩
        · split at h
          · obtain ⟨hs, hb⟩ := buildLatchEntriesGo_wf rem (lIdx + 1) (acc.push .free) res
              (hpush .free trivial) h
            simp only [Array.size_push] at hs
            exact ⟨by omega, hb⟩
          · simp at h
    · simp only [hf] at h
      cases ent with
      | goldBit g inv =>
        dsimp only at h
        split at h
        · next hlt =>
          obtain ⟨hs, hb⟩ := buildLatchEntriesGo_wf rem (lIdx + 1)
            (acc.push (.goldBit g inv)) res (hpush (.goldBit g inv) hlt) h
          simp only [Array.size_push] at hs
          exact ⟨by omega, hb⟩
        · simp at h
      | constVal v =>
        dsimp only at h
        obtain ⟨hs, hb⟩ := buildLatchEntriesGo_wf rem (lIdx + 1)
          (acc.push (.constVal v)) res (hpush (.constVal v) trivial) h
        simp only [Array.size_push] at hs
        exact ⟨by omega, hb⟩
      | free =>
        dsimp only at h
        obtain ⟨hs, hb⟩ := buildLatchEntriesGo_wf rem (lIdx + 1)
          (acc.push .free) res (hpush .free trivial) h
        simp only [Array.size_push] at hs
        exact ⟨by omega, hb⟩

/-- Every `RMap` built by `buildRMapVerified` satisfies `rm.Wf I0 L0 L1` and `L0 ≤ 0x7FFFFFFE`. -/
theorem buildRMapVerified_wf {I0 L0 O0 I1 L1 O1 : Nat}
    {goldSyms implSyms : AigerSymTable} {mode : RMapMatchMode} {allowFreeImpl : Bool}
    {latchOverrides : List (Nat × RMapEntry)} {piOverrides : List (Nat × Bool)} {rm : RMap}
    (h : buildRMapVerified I0 L0 O0 I1 L1 O1 goldSyms implSyms mode allowFreeImpl
      latchOverrides piOverrides = some rm) :
    O0 = O1 ∧ L0 ≤ 0x7FFFFFFE ∧ rm.Wf I0 L0 L1 ∧ rm.piConsts.length ≤ piOverrides.length := by
  unfold buildRMapVerified at h
  split at h
  · next hok =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    let useNames := rmapUseNames mode goldSyms implSyms
    dsimp only at h
    by_cases hbad : useNames &&
        (!uniqueSymNames goldSyms.latchNames || !uniqueSymNames implSyms.latchNames)
    · simp [useNames, hbad] at h
    · simp only [useNames, hbad, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at h
      rcases hov : validateLatchOverrides L0 L1 latchOverrides [] with _ | ovs
      · simp [hov] at h
      simp only [hov] at h
      rcases hent : buildLatchEntriesGo L0 (rmapUseNames mode goldSyms implSyms) allowFreeImpl
          goldSyms.latchNames implSyms.latchNames ovs L1 0 #[] with _ | entries
      · simp [hent] at h
      simp only [hent] at h
      rcases hpi : buildPiConstsSorted I0 I1 piOverrides [] with _ | pcs
      · simp [hpi] at h
      simp only [hpi, Option.some.injEq] at h
      subst h
      obtain ⟨hsz, hbd⟩ := buildLatchEntriesGo_wf L1 0 #[] entries (fun _ hx => by simp at hx) hent
      obtain ⟨hp_bd, hp_pw, hp_len⟩ := buildPiConstsSorted_wf piOverrides [] pcs
        (fun _ hx => by simp at hx) List.Pairwise.nil hpi
      exact ⟨hok.1, hok.2, {
        entries_sz := by simpa using hsz
        entries_bd := hbd
        pi_bd := hp_bd
        pi_sorted := hp_pw
      }, by simpa using hp_len⟩
  · simp at h

/-- End-to-end `RMAP1` generator round-trip: `buildRMapBytesFromAiger` produces valid `RMAP1`
bytes that `parseRMap` decodes back to a `Wf` `RMap` on `(g0.base.I, g0.base.L, g1.base.L)`. -/
theorem parseRMap_buildRMapBytesFromAiger {bs0 bs1 rmapBs : List UInt8}
    {mode : RMapMatchMode} {allowFreeImpl : Bool}
    {latchOverrides : List (Nat × RMapEntry)} {piOverrides : List (Nat × Bool)}
    (h : buildRMapBytesFromAiger bs0 bs1 mode allowFreeImpl latchOverrides piOverrides =
      some rmapBs) :
    ∃ (g0 g1 : Aiger19) (rm : RMap),
      parseAnyAiger19 bs0 = some g0 ∧
      parseAnyAiger19 bs1 = some g1 ∧
      g0.Wf ∧ g1.Wf ∧
      rm.Wf g0.base.I g0.base.L g1.base.L ∧
      parseRMap rmapBs g0.base.I g0.base.L g1.base.L = some rm := by
  unfold buildRMapBytesFromAiger at h
  simp only [bind, Option.bind] at h
  rcases hs0 : parseAnyAiger19WithSyms bs0 with _ | ⟨g0, syms0⟩
  · simp [hs0] at h
  simp only [hs0] at h
  rcases hs1 : parseAnyAiger19WithSyms bs1 with _ | ⟨g1, syms1⟩
  · simp [hs1] at h
  simp only [hs1] at h
  split at h
  · next hbds =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbds
    rcases hrm : buildRMapVerified g0.base.I g0.base.L g0.base.O g1.base.I g1.base.L g1.base.O
        syms0 syms1 mode allowFreeImpl latchOverrides piOverrides with _ | rm
    · simp [hrm] at h
    simp only [hrm, Option.some.injEq] at h
    subst h
    have hp0 : parseAnyAiger19 bs0 = some g0 := by
      unfold parseAnyAiger19WithSyms at hs0
      simp only [bind, Option.bind] at hs0
      rcases hp : parseAnyAiger19WithPos bs0 with _ | ⟨g0', pos0⟩
      · simp [hp] at hs0
      simp only [hp] at hs0
      rcases hst : parseAigerSymTable bs0 pos0 g0'.base.I g0'.base.L g0'.base.O with _ | _
      · simp [hst] at hs0
      simp only [hst, Option.some.injEq, Prod.mk.injEq] at hs0
      rcases hs0 with ⟨rfl, _⟩
      unfold parseAnyAiger19; simp [hp]
    have hp1 : parseAnyAiger19 bs1 = some g1 := by
      unfold parseAnyAiger19WithSyms at hs1
      simp only [bind, Option.bind] at hs1
      rcases hp : parseAnyAiger19WithPos bs1 with _ | ⟨g1', pos1⟩
      · simp [hp] at hs1
      simp only [hp] at hs1
      rcases hst : parseAigerSymTable bs1 pos1 g1'.base.I g1'.base.L g1'.base.O with _ | _
      · simp [hst] at hs1
      simp only [hst, Option.some.injEq, Prod.mk.injEq] at hs1
      rcases hs1 with ⟨rfl, _⟩
      unfold parseAnyAiger19; simp [hp]
    obtain ⟨_, hL0_bd, hrm_wf, hpi_len⟩ := buildRMapVerified_wf hrm
    have hNP : rm.piConsts.length < 2 ^ 32 := Nat.lt_of_le_of_lt hpi_len hbds.2
    exact ⟨g0, g1, rm, hp0, hp1, parseAnyAiger19_wf hp0, parseAnyAiger19_wf hp1, hrm_wf,
      parseRMap_encodeRMapFull hrm_wf hbds.1.1 hL0_bd hbds.1.2 hNP⟩
  · simp at h

end
end LeanQbe.T.Examples.Cec.Seq
