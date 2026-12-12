/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.CircuitLib.AigStrash
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Shared Pure-Lean Binary & ASCII AIGER 1.0/1.9 Parsers & Encoders (`CircuitLib.Aiger19`)

Canonical `0`-C0/`0`-WP/`0`-`Seq.Model` pure-Lean binary `.aig` and ASCII `.aag` AIGER 1.0/1.9
specification, parsers, symbol-table reader, and encoders (`<= std3`):
- ASTs & structural well-formedness: `LatchReset`, `AigerHdr`, `AigerHdr19`, `AigerSeq`,
  `AigerSeq.Wf`, `Aiger19`, `Aiger19.Wf`, `AigerSymTable`.
- Shared byte/token/section parsers: `parseCh`, `parseDecAux`, `parseDec`, `parseVarintAux`,
  `parseVarint`, `parseAigerHdrPrefix`, `parseHdr19Tail`, `parseAigerHdr`, `parseAigerHdr19`,
  `parseLatchesAux`, `parseAigOutsAux`, `parseLitSecAux`, `parseJusticeSizesAux`,
  `parseJusticeLitsAux`, `parseAigAndsAux`, `parseAigerSeq`, `parseAiger19`, `parseAag19`,
  `parseAnyAiger19WithPos`, `parseAnyAiger19`, `parseAigerSymTable`, `parseAnyAiger19WithSyms`.
- Canonical ASCII decimal, 7-bit LEB128 varint, and binary AIGER 1.0/1.9 encoders (`encodeDec`,
  `encodeVarint`, `encodeAigerSeq`) with round-trip, conservativity, and `Wf` theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Seq

open LeanQbe.T.Examples.Bitblast.Ref

/-! ## 1. Pure AIGER 1.0/1.9 Data Models & Structural Well-Formedness -/

section DataModels
@[expose] public section

/-- Reset behavior of an AIGER latch (`0` = false, `1` = true, `undef` = nondeterministic). -/
inductive LatchReset where
  | zero
  | one
  | undef
  deriving DecidableEq, Repr

/-- Convert a Boolean reset value to `LatchReset` (`false ↦ .zero`, `true ↦ .one`). -/
def LatchReset.ofBool (b : Bool) : LatchReset :=
  if b then .one else .zero

/-- Parsed binary AIGER 1.0/1.9 sequential circuit (`M = I + L + A`). -/
structure AigerSeq where
  I : Nat
  L : Nat
  O : Nat
  A : Nat
  latchNext : Array UInt32
  latchReset : Array LatchReset
  outs : Array UInt32
  ands : Array (UInt32 × UInt32)
  deriving DecidableEq, Repr

/-- Maximum variable index `M = I + L + A`. -/
def AigerSeq.M (g : AigerSeq) : Nat := g.I + g.L + g.A

/-- Well-formedness of `AigerSeq`: sizes match, `M ≤ 0x03FFFFFE`, literals bounded by `2*M+1`,
and AND gates strictly topological and sorted. -/
structure AigerSeq.Wf (g : AigerSeq) : Prop where
  m_le : g.M ≤ 0x03FFFFFE
  latchNext_sz : g.latchNext.size = g.L
  latchReset_sz : g.latchReset.size = g.L
  outs_sz : g.outs.size = g.O
  ands_sz : g.ands.size = g.A
  latchNext_bd : ∀ i (_h : i < g.latchNext.size), g.latchNext[i].toNat ≤ 2 * g.M + 1
  outs_bd : ∀ j (_h : j < g.outs.size), g.outs[j].toNat ≤ 2 * g.M + 1
  ands_wf : ∀ j (_h : j < g.ands.size),
    (g.ands[j].1 >>> 1).toNat < g.I + g.L + 1 + j ∧
    (g.ands[j].2 >>> 1).toNat < g.I + g.L + 1 + j ∧
    g.ands[j].1.toNat ≤ g.ands[j].2.toNat

/-- View `AigerSeq` as a combinational `Bitblast.Ref.Aig` with `I + L` atoms. -/
def AigerSeq.toAig (g : AigerSeq) : Aig where
  A := g.I + g.L
  nodes := g.ands

/-- Parsed binary AIGER 1.0 header `(M, I, L, O, A)`. -/
structure AigerHdr where
  M : Nat
  I : Nat
  L : Nat
  O : Nat
  A : Nat
  deriving DecidableEq, Repr

/-- Parsed binary/ASCII AIGER 1.9 header `(M, I, L, O, A, B, C, J, F, nFields)`. -/
structure AigerHdr19 extends AigerHdr where
  B : Nat
  C : Nat
  J : Nat
  F : Nat
  nFields : Nat
  deriving DecidableEq, Repr

/-- Trusted. AIGER 1.9 model = 1.0 core + property sections (`B`, `C`, `J`, `F`). -/
structure Aiger19 where
  base     : AigerSeq
  bad      : Array UInt32
  cons     : Array UInt32
  justice  : Array (Array UInt32)
  fair     : Array UInt32
  nFields  : Nat
  deriving DecidableEq, Repr

/-- Embed an AIGER 1.0 `AigerSeq` as a 5-field `Aiger19` with empty property sections. -/
def Aiger19.ofSeq (g : AigerSeq) : Aiger19 where
  base := g
  bad := #[]
  cons := #[]
  justice := #[]
  fair := #[]
  nFields := 5

/-- Active safety output literals: `outs` when `B = 0` (HWMCC'10 legacy mode), else `bad`. -/
def Aiger19.badLits (g : Aiger19) : Array UInt32 :=
  if g.bad.size = 0 then g.base.outs else g.bad

/-- Well-formedness of `Aiger19`: `base.Wf` and all property literals bounded by `2*M+1`. -/
structure Aiger19.Wf (g : Aiger19) : Prop where
  base_wf : g.base.Wf
  bad_bd : ∀ i (_h : i < g.bad.size), g.bad[i].toNat ≤ 2 * g.base.M + 1
  cons_bd : ∀ i (_h : i < g.cons.size), g.cons[i].toNat ≤ 2 * g.base.M + 1
  justice_bd : ∀ i (_hi : i < g.justice.size) j (_hj : j < g.justice[i].size),
    g.justice[i][j].toNat ≤ 2 * g.base.M + 1
  fair_bd : ∀ i (_h : i < g.fair.size), g.fair[i].toNat ≤ 2 * g.base.M + 1

/-- Decoded AIGER symbol table (`i<idx> <name>`, `l<idx> <name>`, `o<idx> <name>`). -/
structure AigerSymTable where
  piNames : List (Nat × List UInt8)
  latchNames : List (Nat × List UInt8)
  poNames : List (Nat × List UInt8)
  deriving DecidableEq, Repr

end
end DataModels

@[simp] public theorem LatchReset.ofBool_false : LatchReset.ofBool false = .zero := rfl
@[simp] public theorem LatchReset.ofBool_true : LatchReset.ofBool true = .one := rfl

public theorem AigerSeq.toAig_wf {g : AigerSeq} (hwf : g.Wf) : g.toAig.Wf := by
  intro j hj
  have h := hwf.ands_wf j hj
  exact ⟨h.1, h.2.1⟩

public theorem Aiger19.Wf.badLits_bd {g : Aiger19} (hwf : g.Wf) :
    ∀ i (_h : i < g.badLits.size), g.badLits[i].toNat ≤ 2 * g.base.M + 1 := by
  intro i hi
  unfold badLits at hi ⊢
  by_cases hz : g.bad.size = 0 <;> simp only [hz, ↓reduceIte] at hi ⊢
  · exact hwf.base_wf.outs_bd i hi
  · exact hwf.bad_bd i hi

end LeanQbe.T.Examples.Cec.Seq

namespace LeanQbe.T.Examples.CircuitLib.Aiger19

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.CircuitLib.AigStrash (aigerMaxM)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigGrind

export LeanQbe.T.Examples.Cec.Seq
  (LatchReset AigerSeq AigerHdr AigerHdr19 Aiger19 AigerSymTable)

/-! ## 2. Shared Token, Header, & Section Parsers (Binary `.aig` & ASCII `.aag` 1.0/1.9) -/

section Parsers
@[expose] public section

/-- Parse unsigned 32-bit ASCII decimal integer (`1..10` digits, `≤ 0xFFFFFFFF`). -/
def parseDecAux (bs : List UInt8) (pos v nd : Nat) : Option (UInt32 × Nat) :=
  if h : pos < bs.length then
    let c := bs[pos].toNat
    if 48 ≤ c && c ≤ 57 then
      let v' := v * 10 + (c - 48)
      let nd' := nd + 1
      if 10 < nd' || 0xFFFFFFFF < v' then none
      else parseDecAux bs (pos + 1) v' nd'
    else
      if nd == 0 then none else some (UInt32.ofNat v, pos)
  else
    if nd == 0 then none else some (UInt32.ofNat v, pos)
termination_by bs.length - pos

/-- Parse an unsigned 32-bit ASCII decimal integer starting at `pos`. -/
def parseDec (bs : List UInt8) (pos : Nat) : Option (UInt32 × Nat) :=
  parseDecAux bs pos 0 0

/-- Require exact byte `c` at `pos` and advance `pos + 1`. -/
def parseCh (bs : List UInt8) (pos : Nat) (c : UInt8) : Option Nat :=
  if h : pos < bs.length then
    if bs[pos] == c then some (pos + 1) else none
  else
    none

/-- Parse unsigned 32-bit LEB128 varint (at most 5 bytes, value `≤ 0xFFFFFFFF`). -/
def parseVarintAux (bs : List UInt8) (pos x i : Nat) : Option (UInt32 × Nat) :=
  if i < 5 then
    if h : pos < bs.length then
      let c := bs[pos].toNat
      let x' := x ||| ((c &&& 0x7F) <<< (7 * i))
      if (c &&& 0x80) == 0 then
        if 0xFFFFFFFF < x' then none else some (UInt32.ofNat x', pos + 1)
      else
        parseVarintAux bs (pos + 1) x' (i + 1)
    else
      none
  else
    none
termination_by 5 - i

/-- Parse an unsigned 32-bit LEB128 varint starting at `pos`. -/
def parseVarint (bs : List UInt8) (pos : Nat) : Option (UInt32 × Nat) :=
  parseVarintAux bs pos 0 0

/-- Parse `"aig M I L O A\n"` header starting at byte 0. -/
def parseAigerHdr (bs : List UInt8) : Option (AigerHdr × Nat) := do
  let p1 ← parseCh bs 0 97
  let p2 ← parseCh bs p1 105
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
  let p14 ← parseCh bs p13 10
  let M := m32.toNat
  let I := i32.toNat
  let L := l32.toNat
  let O := o32.toNat
  let A := a32.toNat
  if M ≤ aigerMaxM && M == I + L + A then
    some ({ M := M, I := I, L := L, O := O, A := A }, p14)
  else
    none

/-- Parse the mandatory 5-field binary header prefix `"aig M I L O A"`. -/
def parseAigerHdrPrefix (bs : List UInt8) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let p1 ← parseCh bs 0 97
  let p2 ← parseCh bs p1 105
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

/-- Parse up to `rem` optional space-separated decimal fields terminated by `'\n'`. -/
def parseHdr19Tail (bs : List UInt8) (pos : Nat) :
    Nat → List Nat → Option (List Nat × Nat)
  | 0, acc =>
    match parseCh bs pos 10 with
    | some pEnd => some (acc.reverse, pEnd)
    | none => none
  | rem + 1, acc =>
    match parseCh bs pos 10 with
    | some pEnd => some (acc.reverse, pEnd)
    | none =>
      match parseCh bs pos 32 with
      | none => none
      | some pSp =>
        match parseDec bs pSp with
        | none => none
        | some (v, pNext) => parseHdr19Tail bs pNext rem (v.toNat :: acc)

/-- Trusted. `"aig M I L O A[ B[ C[ J[ F]]]]\n"`; omitted fields are 0. -/
def parseAigerHdr19 (bs : List UInt8) : Option (AigerHdr19 × Nat) := do
  let (M, I, L, O, A, p13) ← parseAigerHdrPrefix bs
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

/-- Parse `k` AIGER 1.0/1.9 latch lines starting at `idx`. -/
def parseLatchesAux (bs : List UInt8) (I M total idx pos : Nat)
    (accNxt : Array UInt32) (accRst : Array LatchReset) :
    Option (Array UInt32 × Array LatchReset × Nat) :=
  if idx < total then
    match parseDec bs pos with
    | none => none
    | some (nxt, pos1) =>
      if 2 * M + 1 < nxt.toNat then none
      else if h : pos1 < bs.length then
        let b := bs[pos1]
        if b == 10 then
          parseLatchesAux bs I M total (idx + 1) (pos1 + 1)
            (accNxt.push nxt) (accRst.push .zero)
        else if b == 32 then
          match parseDec bs (pos1 + 1) with
          | none => none
          | some (rst, pos2) =>
            match parseCh bs pos2 10 with
            | none => none
            | some pos3 =>
              let lr :=
                if rst == 0 then some LatchReset.zero
                else if rst == 1 then some LatchReset.one
                else if rst.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
                else none
              match lr with
              | none => none
              | some r =>
                parseLatchesAux bs I M total (idx + 1) pos3
                  (accNxt.push nxt) (accRst.push r)
        else
          none
      else
        none
  else
    some (accNxt, accRst, pos)
termination_by total - idx

/-- Parse `k` AIGER output literal lines (`<lit>\n`, `lit ≤ 2*M+1`). -/
def parseAigOutsAux (bs : List UInt8) (M : Nat) :
    Nat → Nat → Array UInt32 → Option (Array UInt32 × Nat)
  | 0, pos, acc => some (acc, pos)
  | k + 1, pos, acc =>
    match parseDec bs pos with
    | none => none
    | some (lit, pos1) =>
      if 2 * M + 1 < lit.toNat then none
      else
        match parseCh bs pos1 10 with
        | none => none
        | some pos2 => parseAigOutsAux bs M k pos2 (acc.push lit)

/-- Literal-section reader (B, C, F, justice literal lists): `cnt` lines `lit\n`, `lit ≤ 2M+1`. -/
def parseLitSecAux (bs : List UInt8) (M cnt pos : Nat) (acc : Array UInt32) :
    Option (Array UInt32 × Nat) :=
  parseAigOutsAux bs M cnt pos acc

/-- Parse `cnt` justice-size lines (`<sz>\n`), accumulating into `acc`. -/
def _root_.LeanQbe.T.Examples.Cec.Seq.parseJusticeSizesAux (bs : List UInt8) :
    Nat → Nat → Array Nat → Option (Array Nat × Nat)
  | 0, pos, acc => some (acc, pos)
  | k + 1, pos, acc =>
    match parseDec bs pos with
    | none => none
    | some (sz, pos1) =>
      match parseCh bs pos1 10 with
      | none => none
      | some pos2 => parseJusticeSizesAux bs k pos2 (acc.push sz.toNat)

/-- Parse justice literal lists for each size in `sizes[idx .. sizes.size)`. -/
def _root_.LeanQbe.T.Examples.Cec.Seq.parseJusticeLitsAux (bs : List UInt8) (M : Nat)
    (sizes : Array Nat) (idx pos : Nat) (acc : Array (Array UInt32)) :
    Option (Array (Array UInt32) × Nat) :=
  if h : idx < sizes.size then
    match parseLitSecAux bs M sizes[idx] pos #[] with
    | none => none
    | some (lits, pos1) =>
      parseJusticeLitsAux bs M sizes (idx + 1) pos1 (acc.push lits)
  else
    some (acc, pos)
termination_by sizes.size - idx

export LeanQbe.T.Examples.Cec.Seq (parseJusticeSizesAux parseJusticeLitsAux)

theorem parseJusticeSizesAux_zero (bs : List UInt8) (pos : Nat) (acc : Array Nat) :
    parseJusticeSizesAux bs 0 pos acc = some (acc, pos) := by
  have _ := @_root_.LeanQbe.T.Examples.Cec.Seq.parseJusticeSizesAux.eq_2
  have _ := @_root_.LeanQbe.T.Examples.Cec.Seq.parseJusticeLitsAux.eq_1
  exact _root_.LeanQbe.T.Examples.Cec.Seq.parseJusticeSizesAux.eq_1 bs pos acc

/-- Parse `A` delta-varint AND gates starting at index `j`. -/
def parseAigAndsAux (bs : List UInt8) (I L total j pos : Nat)
    (acc : Array (UInt32 × UInt32)) : Option (Array (UInt32 × UInt32) × Nat) :=
  if j < total then
    let lhs := 2 * (I + L + 1 + j)
    match parseVarint bs pos with
    | none => none
    | some (d0, pos1) =>
      if d0 == 0 || lhs < d0.toNat then none
      else
        let r0 := lhs - d0.toNat
        match parseVarint bs pos1 with
        | none => none
        | some (d1, pos2) =>
          if r0 < d1.toNat then none
          else
            let r1 := r0 - d1.toNat
            parseAigAndsAux bs I L total (j + 1) pos2
              (acc.push (UInt32.ofNat r1, UInt32.ofNat r0))
  else
    some (acc, pos)
termination_by total - j

/-- Parse a complete binary AIGER 1.0/1.9 buffer (`aig M I L O A\n`, latches, outputs, ANDs). -/
def parseAigerSeq (bs : List UInt8) : Option AigerSeq := do
  let (hdr, p1) ← parseAigerHdr bs
  let (lnxt, lrst, p2) ← parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[]
  let (outs, p3) ← parseAigOutsAux bs hdr.M hdr.O p2 #[]
  let (ands, _) ← parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[]
  some {
    I := hdr.I
    L := hdr.L
    O := hdr.O
    A := hdr.A
    latchNext := lnxt
    latchReset := lrst
    outs := outs
    ands := ands
  }

/-- Trusted. Sections in file order: latches, outputs, B, C, J sizes, J lits, F, ANDs. -/
def parseAiger19 (bs : List UInt8) : Option Aiger19 := do
  let (hdr, p1) ← parseAigerHdr19 bs
  let (lnxt, lrst, p2) ← parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[]
  let (outs, p3) ← parseAigOutsAux bs hdr.M hdr.O p2 #[]
  let (bad, p4) ← parseLitSecAux bs hdr.M hdr.B p3 #[]
  let (cons, p5) ← parseLitSecAux bs hdr.M hdr.C p4 #[]
  let (jSizes, p6) ← parseJusticeSizesAux bs hdr.J p5 #[]
  let (justice, p7) ← parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[]
  let (fair, p8) ← parseLitSecAux bs hdr.M hdr.F p7 #[]
  let (ands, _) ← parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[]
  some {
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
  }

end
end Parsers

/-! ## 3. Shared ASCII `.aag` 1.0/1.9, Unified `.aig`/`.aag` Dispatcher, & Symbol Table -/

private def parseHdr19Char (c1 : UInt8) (bs : List UInt8) : Option (AigerHdr19 × Nat) := do
  let p1 ← parseCh bs 0 97
  let p2 ← parseCh bs p1 c1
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
  let (fields, p14) ← parseHdr19Tail bs p13 4 []
  let M := m32.toNat
  let I := i32.toNat
  let L := l32.toNat
  let O := o32.toNat
  let A := a32.toNat
  if M ≤ aigerMaxM && M == I + L + A then
    some ({
      M := M, I := I, L := L, O := O, A := A
      B := fields.getD 0 0, C := fields.getD 1 0, J := fields.getD 2 0, F := fields.getD 3 0
      nFields := 5 + fields.length
    }, p14)
  else
    none

private def parseAagInputsGo (bs : List UInt8) : Nat → Nat → Nat → Option Nat
  | 0, _, pos => some pos
  | rem + 1, idx, pos => do
    let (lit, pos1) ← parseDec bs pos
    if lit.toNat == 2 * (idx + 1) then
      let pos2 ← parseCh bs pos1 10
      parseAagInputsGo bs rem (idx + 1) pos2
    else
      none

private def decodeLatchReset (lhs : Nat) (rst : UInt32) : Option LatchReset :=
  if rst == 0 then some .zero
  else if rst == 1 then some .one
  else if rst.toNat == lhs then some .undef
  else none

private def parseAagLatchesGo (bs : List UInt8) (I M : Nat) :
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
        let r ← decodeLatchReset lhs rst
        parseAagLatchesGo bs I M rem (idx + 1) pos5 (accN.push nxt) (accR.push r)
      else
        none
    else
      none

private def parseAagAndsGo (bs : List UInt8) (I L : Nat) :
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

private def parseAag19WithPos (bs : List UInt8) : Option (Aiger19 × Nat) := do
  let (hdr, p1) ← parseHdr19Char 97 bs
  let p2 ← parseAagInputsGo bs hdr.I 0 p1
  let (lnxt, lrst, p3) ← parseAagLatchesGo bs hdr.I hdr.M hdr.L 0 p2 #[] #[]
  let (outs, p4) ← parseAigOutsAux bs hdr.M hdr.O p3 #[]
  let (bad, p5) ← parseLitSecAux bs hdr.M hdr.B p4 #[]
  let (cons, p6) ← parseLitSecAux bs hdr.M hdr.C p5 #[]
  let (jSizes, p7) ← parseJusticeSizesAux bs hdr.J p6 #[]
  let (justice, p8) ← parseJusticeLitsAux bs hdr.M jSizes 0 p7 #[]
  let (fair, p9) ← parseLitSecAux bs hdr.M hdr.F p8 #[]
  let (ands, p10) ← parseAagAndsGo bs hdr.I hdr.L hdr.A 0 p9 #[]
  some ({
    base := {
      I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A
      latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands
    }
    bad := bad, cons := cons, justice := justice, fair := fair, nFields := hdr.nFields
  }, p10)

private def parseAiger19WithPos (bs : List UInt8) : Option (Aiger19 × Nat) := do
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
      I := hdr.I, L := hdr.L, O := hdr.O, A := hdr.A
      latchNext := lnxt, latchReset := lrst, outs := outs, ands := ands
    }
    bad := bad, cons := cons, justice := justice, fair := fair, nFields := hdr.nFields
  }, p9)

/-- Parse ASCII `.aag` 1.0/1.9 into `Aiger19`. -/
public def parseAag19 (bs : List UInt8) : Option Aiger19 :=
  (parseAag19WithPos bs).map Prod.fst

/-- Unified `.aig` / `.aag` 1.0/1.9 parser returning `(g, posAfterBody)`. -/
public def parseAnyAiger19WithPos (bs : List UInt8) : Option (Aiger19 × Nat) :=
  match bs with
  | 97 :: 105 :: 103 :: _ => parseAiger19WithPos bs
  | 97 :: 97 :: 103 :: _ => parseAag19WithPos bs
  | _ => none

/-- Unified `.aig` / `.aag` 1.0/1.9 parser returning `Aiger19`. -/
public def parseAnyAiger19 (bs : List UInt8) : Option Aiger19 :=
  (parseAnyAiger19WithPos bs).map Prod.fst

private def scanLineGo (bs : List UInt8) : Nat → Nat → List UInt8 → List UInt8 × Nat
  | 0, pos, acc => (acc.reverse, pos)
  | fuel + 1, pos, acc =>
    if h : pos < bs.length then
      if bs[pos] == 10 then (acc.reverse, pos + 1)
      else scanLineGo bs fuel (pos + 1) (bs[pos] :: acc)
    else
      (acc.reverse, pos)

private def parseSymLine (line : List UInt8) : Option (UInt8 × Nat × List UInt8) :=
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

private def parseAigerSymTableGo (bs : List UInt8) (I L O : Nat) :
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
public def parseAigerSymTable (bs : List UInt8) (pos I L O : Nat) :
    Option AigerSymTable :=
  parseAigerSymTableGo bs I L O (bs.length - pos + 1) pos [] [] []

/-- Parse `.aig` or `.aag` 1.0/1.9 together with its validated symbol table. -/
public def parseAnyAiger19WithSyms (bs : List UInt8) :
    Option (Aiger19 × AigerSymTable) := do
  let (g, pos) ← parseAnyAiger19WithPos bs
  let syms ← parseAigerSymTable bs pos g.base.I g.base.L g.base.O
  some (g, syms)

/-! ## 4. One-Step Unfoldings, Conservativity, & Well-Formedness Proofs -/

private theorem parseHdr19Tail_of_newline {bs : List UInt8} {pos pEnd : Nat}
    (h : parseCh bs pos 10 = some pEnd) :
    parseHdr19Tail bs pos 4 [] = some ([], pEnd) := by
  simp [parseHdr19Tail, h]

private theorem parseHdr19Tail_props {bs : List UInt8} :
    ∀ rem pos acc fields pEnd,
      parseHdr19Tail bs pos rem acc = some (fields, pEnd) →
      acc.length ≤ fields.length ∧ fields.length ≤ acc.length + rem ∧
      (fields.length = acc.length → parseCh bs pos 10 = some pEnd ∧ fields = acc.reverse) := by
  intro rem; induction rem with
  | zero =>
    intro pos acc fields pEnd h
    unfold parseHdr19Tail at h
    rcases hc : parseCh bs pos 10 with _ | p10 <;> simp [hc] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, by simp, fun _ => ⟨rfl, rfl⟩⟩
  | succ rem ih =>
    intro pos acc fields pEnd h
    unfold parseHdr19Tail at h
    rcases hc : parseCh bs pos 10 with _ | p10 <;> simp only [hc] at h
    · rcases hs : parseCh bs pos 32 with _ | pSp <;> simp only [hs] at h; · contradiction
      rcases hd : parseDec bs pSp with _ | ⟨v, pNext⟩ <;> simp only [hd] at h; · contradiction
      obtain ⟨hge, hle, _⟩ := ih pNext (v.toNat :: acc) fields pEnd h
      simp only [List.length_cons] at hge hle
      exact ⟨by omega, by omega, fun _ => by omega⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, by simp, fun _ => ⟨rfl, rfl⟩⟩

private theorem parseAigerHdr_eq_prefix (bs : List UInt8) :
    parseAigerHdr bs = (do
      let (M, I, L, O, A, p13) ← parseAigerHdrPrefix bs
      let p14 ← parseCh bs p13 10
      if M ≤ aigerMaxM && M == I + L + A then
        some ({ M := M, I := I, L := L, O := O, A := A }, p14)
      else none) := by
  unfold parseAigerHdr parseAigerHdrPrefix
  simp only [bind, Option.bind]
  repeat (cases parseCh bs _ _ <;> simp; try (cases parseDec bs _ <;> simp))

private theorem parseAigerHdr19_eq_char (bs : List UInt8) :
    parseAigerHdr19 bs = parseHdr19Char 105 bs := by
  unfold parseAigerHdr19 parseAigerHdrPrefix parseHdr19Char
  simp only [bind, Option.bind]
  repeat (cases parseCh bs _ _ <;> simp; try (cases parseDec bs _ <;> simp))

private theorem parseHdr19Char_wf {c1 : UInt8} {bs : List UInt8} {hdr : AigerHdr19} {p1 : Nat}
    (h : parseHdr19Char c1 bs = some (hdr, p1)) :
    hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A ∧
      5 ≤ hdr.nFields ∧ hdr.nFields ≤ 9 := by
  unfold parseHdr19Char at h
  simp only [bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, ⟨m32, _⟩, _, _, _, ⟨i32, _⟩, _, _, _,
    ⟨l32, _⟩, _, _, _, ⟨o32, _⟩, _, _, _, ⟨a32, p13⟩, _, ⟨fields, p14⟩, h14, h⟩
  obtain ⟨_, hle, _⟩ := parseHdr19Tail_props 4 p13 [] fields p14 h14
  by_cases hc : (m32.toNat ≤ aigerMaxM && m32.toNat == i32.toNat + l32.toNat + a32.toNat) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases h with ⟨rfl, _⟩
    exact ⟨hc.1, hc.2, by dsimp only; omega, by dsimp only; simp at hle; omega⟩
  · simp [hc] at h

private theorem parseAigerHdr_wf {bs : List UInt8} {hdr : AigerHdr} {p1 : Nat}
    (h : parseAigerHdr bs = some (hdr, p1)) :
    hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A := by
  rw [parseAigerHdr_eq_prefix] at h
  simp only [bind, Option.bind] at h
  rcases hpx : parseAigerHdrPrefix bs with _ | ⟨M, I, L, O, A, p13⟩ <;> simp only [hpx] at h
  · contradiction
  rcases h14 : parseCh bs p13 10 with _ | p14 <;> simp only [h14] at h; · contradiction
  by_cases hc : (M ≤ aigerMaxM && M == I + L + A) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases h with ⟨rfl, _⟩; exact hc
  · simp [hc] at h

public section

theorem parseCh_elim {bs : List UInt8} {pos : Nat} {c : UInt8} {pos' : Nat}
    (h : parseCh bs pos c = some pos') :
    ∃ hlt : pos < bs.length, bs[pos]'hlt = c ∧ pos' = pos + 1 := by
  unfold parseCh at h
  by_cases hlt : pos < bs.length
  · simp only [hlt, ↓reduceDIte] at h
    by_cases hbeq : bs[pos]'hlt = c
    · simp only [hbeq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hlt, hbeq, h.symm⟩
    · simp [beq_false_of_ne hbeq] at h
  · simp [hlt] at h

/-- One-step unfolding of `parseDecAux`. -/
theorem parseDecAux_step (bs : List UInt8) (pos v nd : Nat) :
    parseDecAux bs pos v nd =
      if h : pos < bs.length then
        let c := bs[pos].toNat
        if 48 ≤ c && c ≤ 57 then
          let v' := v * 10 + (c - 48)
          let nd' := nd + 1
          if 10 < nd' || 0xFFFFFFFF < v' then none
          else parseDecAux bs (pos + 1) v' nd'
        else
          if nd == 0 then none else some (UInt32.ofNat v, pos)
      else
        if nd == 0 then none else some (UInt32.ofNat v, pos) := by
  rw [parseDecAux]

/-- One-step unfolding of `parseVarintAux`. -/
theorem parseVarintAux_step (bs : List UInt8) (pos x i : Nat) :
    parseVarintAux bs pos x i =
      if i < 5 then
        if h : pos < bs.length then
          let c := bs[pos].toNat
          let x' := x ||| ((c &&& 0x7F) <<< (7 * i))
          if (c &&& 0x80) == 0 then
            if 0xFFFFFFFF < x' then none else some (UInt32.ofNat x', pos + 1)
          else
            parseVarintAux bs (pos + 1) x' (i + 1)
        else none
      else none := by
  rw [parseVarintAux]

/-- One-step unfolding of `parseLatchesAux`. -/
theorem parseLatchesAux_step (bs : List UInt8) (I M total idx pos : Nat)
    (accNxt : Array UInt32) (accRst : Array LatchReset) :
    parseLatchesAux bs I M total idx pos accNxt accRst =
      if idx < total then
        match parseDec bs pos with
        | none => none
        | some (nxt, pos1) =>
          if 2 * M + 1 < nxt.toNat then none
          else if h : pos1 < bs.length then
            let b := bs[pos1]
            if b == 10 then
              parseLatchesAux bs I M total (idx + 1) (pos1 + 1)
                (accNxt.push nxt) (accRst.push .zero)
            else if b == 32 then
              match parseDec bs (pos1 + 1) with
              | none => none
              | some (rst, pos2) =>
                match parseCh bs pos2 10 with
                | none => none
                | some pos3 =>
                  let lr :=
                    if rst == 0 then some LatchReset.zero
                    else if rst == 1 then some LatchReset.one
                    else if rst.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
                    else none
                  match lr with
                  | none => none
                  | some r =>
                    parseLatchesAux bs I M total (idx + 1) pos3
                      (accNxt.push nxt) (accRst.push r)
            else none
          else none
      else some (accNxt, accRst, pos) := by
  rw [parseLatchesAux]

/-- One-step unfolding of `parseAigAndsAux`. -/
theorem parseAigAndsAux_step (bs : List UInt8) (I L total j pos : Nat)
    (acc : Array (UInt32 × UInt32)) :
    parseAigAndsAux bs I L total j pos acc =
      if j < total then
        let lhs := 2 * (I + L + 1 + j)
        match parseVarint bs pos with
        | none => none
        | some (d0, pos1) =>
          if d0 == 0 || lhs < d0.toNat then none
          else
            let r0 := lhs - d0.toNat
            match parseVarint bs pos1 with
            | none => none
            | some (d1, pos2) =>
              if r0 < d1.toNat then none
              else
                let r1 := r0 - d1.toNat
                parseAigAndsAux bs I L total (j + 1) pos2
                  (acc.push (UInt32.ofNat r1, UInt32.ofNat r0))
      else some (acc, pos) := by
  rw [parseAigAndsAux]

/-- Header conservativity: any valid 5-field 1.0 header parses identically as 1.9 with
empty `B/C/J/F` counts and `nFields = 5`. -/
theorem parseAigerHdr19_of_hdr {bs : List UInt8} {h : AigerHdr} {p : Nat}
    (hh : parseAigerHdr bs = some (h, p)) :
    parseAigerHdr19 bs =
      some ({ h with B := 0, C := 0, J := 0, F := 0, nFields := 5 }, p) := by
  rw [parseAigerHdr_eq_prefix] at hh
  unfold parseAigerHdr19
  simp only [bind, Option.bind] at hh ⊢
  rcases hpx : parseAigerHdrPrefix bs with _ | ⟨M, I, L, O, A, p13⟩ <;> simp only [hpx] at hh ⊢
  · contradiction
  rcases h14 : parseCh bs p13 10 with _ | p14 <;> simp only [h14] at hh; · contradiction
  rw [parseHdr19Tail_of_newline h14]; dsimp only
  split at hh <;> try contradiction
  next hc =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl, rfl⟩; simp [hc]

/-- Converse header extraction on 5-field headers. -/
theorem parseAigerHdr_of_hdr19 {bs : List UInt8} {h : AigerHdr19} {p : Nat}
    (hh : parseAigerHdr19 bs = some (h, p)) (h5 : h.nFields = 5) :
    parseAigerHdr bs = some (h.toAigerHdr, p) ∧
      h.B = 0 ∧ h.C = 0 ∧ h.J = 0 ∧ h.F = 0 := by
  rw [parseAigerHdr_eq_prefix]
  unfold parseAigerHdr19 at hh
  simp only [bind, Option.bind] at hh ⊢
  rcases hpx : parseAigerHdrPrefix bs with _ | ⟨M, I, L, O, A, p13⟩ <;> simp only [hpx] at hh ⊢
  · contradiction
  rcases h14 : parseHdr19Tail bs p13 4 [] with _ | ⟨fields, p14⟩ <;> simp only [h14] at hh
  · contradiction
  split at hh <;> try contradiction
  next hc =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  rcases hh with ⟨rfl, rfl⟩
  obtain ⟨_, _, hnl⟩ := parseHdr19Tail_props 4 p13 [] fields p14 h14
  obtain ⟨hch10, rfl⟩ := hnl (by dsimp only at h5; omega)
  simp [hch10, hc]

/-- Every `AigerSeq` parsed by `parseAigerSeq` also parses identically under `parseAiger19`
as `Aiger19.ofSeq g`. -/
theorem parseAiger19_of_parseAigerSeq {bs : List UInt8} {g : AigerSeq}
    (h : parseAigerSeq bs = some g) :
    parseAiger19 bs = some (Aiger19.ofSeq g) := by
  unfold parseAigerSeq at h; unfold parseAiger19
  simp only [bind, Option.bind] at h ⊢
  rcases hhdr : parseAigerHdr bs with _ | ⟨hdr, p1⟩ <;> simp only [hhdr] at h; · contradiction
  rw [parseAigerHdr19_of_hdr hhdr]; dsimp only
  rcases hl : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] with _ | ⟨lnxt, lrst, p2⟩ <;>
    simp only [hl] at h ⊢; · contradiction
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p2 #[] with _ | ⟨outs, p3⟩ <;>
    simp only [ho] at h ⊢; · contradiction
  have hbad : parseLitSecAux bs hdr.M 0 p3 #[] = some (#[], p3) := rfl
  have hjs : parseJusticeSizesAux bs 0 p3 #[] = some (#[], p3) := rfl
  have hjl : parseJusticeLitsAux bs hdr.M #[] 0 p3 #[] = some (#[], p3) := by
    simp [parseJusticeLitsAux]
  simp only [hbad, hjs, hjl]
  rcases ha : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[] with _ | ⟨ands, p4⟩ <;>
    simp only [ha, Option.some.injEq] at h ⊢; · contradiction
  subst h; rfl

/-- Converse: any 5-field `Aiger19` parsed by `parseAiger19` parses identically under
`parseAigerSeq` to `h.base`. -/
theorem parseAigerSeq_of_parseAiger19 {bs : List UInt8} {h : Aiger19}
    (hp : parseAiger19 bs = some h) (h5 : h.nFields = 5) :
    parseAigerSeq bs = some h.base := by
  unfold parseAiger19 at hp; unfold parseAigerSeq
  simp only [bind, Option.bind] at hp ⊢
  rcases hhdr : parseAigerHdr19 bs with _ | ⟨hdr, p1⟩ <;> simp only [hhdr] at hp; · contradiction
  rcases hl : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] with _ | ⟨lnxt, lrst, p2⟩ <;>
    simp only [hl] at hp; · contradiction
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p2 #[] with _ | ⟨outs, p3⟩ <;>
    simp only [ho] at hp; · contradiction
  rcases hb : parseLitSecAux bs hdr.M hdr.B p3 #[] with _ | ⟨bad, p4⟩ <;>
    simp only [hb] at hp; · contradiction
  rcases hc : parseLitSecAux bs hdr.M hdr.C p4 #[] with _ | ⟨cons, p5⟩ <;>
    simp only [hc] at hp; · contradiction
  rcases hjs : parseJusticeSizesAux bs hdr.J p5 #[] with _ | ⟨jSizes, p6⟩ <;>
    simp only [hjs] at hp; · contradiction
  rcases hjl : parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[] with _ | ⟨justice, p7⟩ <;>
    simp only [hjl] at hp; · contradiction
  rcases hf : parseLitSecAux bs hdr.M hdr.F p7 #[] with _ | ⟨fair, p8⟩ <;>
    simp only [hf] at hp; · contradiction
  rcases ha : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[] with _ | ⟨ands, p9⟩ <;>
    simp only [ha, Option.some.injEq] at hp; · contradiction
  subst hp
  obtain ⟨hhdr0, hB0, hC0, hJ0, hF0⟩ := parseAigerHdr_of_hdr19 hhdr h5
  rw [hhdr0]; dsimp only; simp only [hl, ho]
  rw [hB0] at hb; simp [parseLitSecAux, parseAigOutsAux] at hb; rcases hb with ⟨rfl, rfl⟩
  rw [hC0] at hc; simp [parseLitSecAux, parseAigOutsAux] at hc; rcases hc with ⟨rfl, rfl⟩
  rw [hJ0] at hjs; simp [parseJusticeSizesAux] at hjs; rcases hjs with ⟨rfl, rfl⟩
  simp [parseJusticeLitsAux] at hjl; rcases hjl with ⟨rfl, rfl⟩
  rw [hF0] at hf; simp [parseLitSecAux, parseAigOutsAux] at hf; rcases hf with ⟨rfl, rfl⟩
  simp only [ha]

theorem parseLatchesAux_wf {bs : List UInt8} {I M total : Nat} :
    ∀ k idx pos accNxt accRst resNxt resRst pos',
      k = total - idx →
      idx ≤ total →
      accNxt.size = idx →
      accRst.size = idx →
      (∀ i (hi : i < accNxt.size), accNxt[i].toNat ≤ 2 * M + 1) →
      parseLatchesAux bs I M total idx pos accNxt accRst = some (resNxt, resRst, pos') →
      resNxt.size = total ∧ resRst.size = total ∧
        ∀ i (hi : i < resNxt.size), resNxt[i].toNat ≤ 2 * M + 1 := by
  intro k; induction k with
  | zero =>
    intro idx pos accNxt accRst resNxt resRst pos' hk hle hsz hszR hbd h
    obtain rfl : idx = total := by omega
    rw [parseLatchesAux_step] at h
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, _⟩; exact ⟨hsz, hszR, hbd⟩
  | succ k ih =>
    intro idx pos accNxt accRst resNxt resRst pos' hk hle hsz hszR hbd h
    have hlt : idx < total := by omega
    rw [parseLatchesAux_step] at h
    simp only [hlt, ↓reduceIte] at h
    rcases hd : parseDec bs pos with _ | ⟨nxt, pos1⟩ <;> simp only [hd] at h; · contradiction
    split at h; · contradiction
    have hpush : ∀ i (hi : i < (accNxt.push nxt).size),
        (accNxt.push nxt)[i].toNat ≤ 2 * M + 1 := by
      intro i hi; rw [Array.getElem_push]; split
      · exact hbd i ‹_›
      · omega
    split at h
    · split at h
      · exact ih (idx + 1) (pos1 + 1) _ _ resNxt resRst pos' (by omega) hlt
          (by simp [hsz]) (by simp [hszR]) hpush h
      · split at h
        · rcases hd2 : parseDec bs (pos1 + 1) with _ | ⟨rst, pos2⟩ <;> simp only [hd2] at h
          · contradiction
          rcases hc : parseCh bs pos2 10 with _ | pos3 <;> simp only [hc] at h
          · contradiction
          split at h; · contradiction
          exact ih (idx + 1) _ _ _ resNxt resRst pos' (by omega) hlt
            (by simp [hsz]) (by simp [hszR]) hpush h
        · contradiction
    · contradiction

theorem parseAigOutsAux_wf {bs : List UInt8} {M k pos : Nat}
    {acc res : Array UInt32} {pos' : Nat}
    (h : parseAigOutsAux bs M k pos acc = some (res, pos'))
    (hbd : ∀ i (hi : i < acc.size), acc[i].toNat ≤ 2 * M + 1) :
    res.size = acc.size + k ∧ ∀ i (hi : i < res.size), res[i].toNat ≤ 2 * M + 1 := by
  induction k generalizing pos acc with
  | zero =>
    simp only [parseAigOutsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact ⟨rfl, hbd⟩
  | succ k ih =>
    unfold parseAigOutsAux at h
    rcases hd : parseDec bs pos with _ | ⟨lit, pos1⟩ <;> simp only [hd] at h; · contradiction
    split at h; · contradiction
    rcases hc : parseCh bs pos1 10 with _ | pos2 <;> simp only [hc] at h; · contradiction
    obtain ⟨hs, hb⟩ := ih h fun i hi => by
      rw [Array.getElem_push]; split
      · exact hbd i ‹_›
      · omega
    exact ⟨by simp at hs; omega, hb⟩

theorem parseAigAndsAux_wf {bs : List UInt8} {I L total : Nat}
    (hIL : I + L + total ≤ aigerMaxM) :
    ∀ k j pos acc res pos',
      k = total - j →
      j ≤ total →
      acc.size = j →
      (∀ i (hi : i < acc.size),
        ((acc[i]'hi).1 >>> (1 : UInt32)).toNat < I + L + 1 + i ∧
        ((acc[i]'hi).2 >>> (1 : UInt32)).toNat < I + L + 1 + i ∧
        (acc[i]'hi).1.toNat ≤ (acc[i]'hi).2.toNat) →
      parseAigAndsAux bs I L total j pos acc = some (res, pos') →
      res.size = total ∧
        ∀ i (hi : i < res.size),
          ((res[i]'hi).1 >>> (1 : UInt32)).toNat < I + L + 1 + i ∧
          ((res[i]'hi).2 >>> (1 : UInt32)).toNat < I + L + 1 + i ∧
          (res[i]'hi).1.toNat ≤ (res[i]'hi).2.toNat := by
  intro k; induction k with
  | zero =>
    intro j pos acc res pos' hk hle hsz hbd h
    obtain rfl : j = total := by omega
    rw [parseAigAndsAux_step] at h
    simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact ⟨hsz, hbd⟩
  | succ k ih =>
    intro j pos acc res pos' hk hle hsz hbd h
    have hlt : j < total := by omega
    rw [parseAigAndsAux_step] at h
    simp only [hlt, ↓reduceIte] at h
    rcases hv0 : parseVarint bs pos with _ | ⟨d0, pos1⟩ <;> simp only [hv0] at h
    · contradiction
    split at h; · contradiction
    next hbad0 =>
    rcases hv1 : parseVarint bs pos1 with _ | ⟨d1, pos2⟩ <;> simp only [hv1] at h
    · contradiction
    split at h; · contradiction
    refine ih (j + 1) pos2 _ res pos' (by omega) hlt (by simp [hsz]) (fun i hi => ?_) h
    simp only [Array.size_push] at hi
    by_cases hi' : i < acc.size
    · simpa only [Array.getElem_push, hi', ↓reduceDIte] using hbd i hi'
    · obtain rfl : i = j := by omega
      simp only [Array.getElem_push, hi', ↓reduceDIte]
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at hbad0
      have hd0_pos : 0 < d0.toNat :=
        Nat.pos_of_ne_zero fun h0 => hbad0.1 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
      have h32 : 2 * (I + L + 1 + i) < 2 ^ 32 := by unfold aigerMaxM at hIL; omega
      rw [u32_lsr1_toNat, u32_lsr1_toNat, UInt32.toNat_ofNat', UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, by omega, by omega⟩

/-- Every successfully parsed `AigerSeq` is well-formed (`g.Wf`). -/
theorem parseAigerSeq_wf {bs : List UInt8} {g : AigerSeq}
    (h : parseAigerSeq bs = some g) : g.Wf := by
  unfold parseAigerSeq at h
  simp only [bind, Option.bind] at h
  rcases hhdr : parseAigerHdr bs with _ | ⟨hdr, p1⟩ <;> simp only [hhdr] at h; · contradiction
  rcases hl : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] with _ | ⟨lnxt, lrst, p2⟩ <;>
    simp only [hl] at h; · contradiction
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p2 #[] with _ | ⟨outs, p3⟩ <;>
    simp only [ho] at h; · contradiction
  rcases ha : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p3 #[] with _ | ⟨ands, p4⟩ <;>
    simp only [ha, Option.some.injEq] at h; · contradiction
  subst h
  obtain ⟨hm_le, hm_eq⟩ := parseAigerHdr_wf hhdr
  obtain ⟨hln_sz, hlr_sz, hln_bd⟩ :=
    parseLatchesAux_wf (hdr.L - 0) 0 p1 #[] #[] lnxt lrst p2 rfl (Nat.zero_le _) rfl rfl
      (fun _ hi => by simp at hi) hl
  obtain ⟨ho_sz, ho_bd⟩ := parseAigOutsAux_wf ho (fun _ hi => by simp at hi)
  obtain ⟨ha_sz, ha_bd⟩ :=
    parseAigAndsAux_wf (by unfold aigerMaxM at *; omega) (hdr.A - 0) 0 p3 #[] ands p4 rfl
      (Nat.zero_le _) rfl (fun _ hi => by simp at hi) ha
  exact ⟨by dsimp only [AigerSeq.M]; unfold aigerMaxM at hm_le; omega,
    hln_sz, hlr_sz, by simpa using ho_sz, ha_sz,
    fun i hi => by simpa [AigerSeq.M, ← hm_eq] using hln_bd i hi,
    fun j hj => by simpa [AigerSeq.M, ← hm_eq] using ho_bd j hj, ha_bd⟩

end

private theorem parseJusticeLitsAux_wf {bs : List UInt8} {M : Nat} {sizes : Array Nat} :
    ∀ k idx pos acc res pos',
      k = sizes.size - idx →
      idx ≤ sizes.size →
      (∀ i (hi : i < acc.size) j (hj : j < acc[i].size), acc[i][j].toNat ≤ 2 * M + 1) →
      parseJusticeLitsAux bs M sizes idx pos acc = some (res, pos') →
      ∀ i (hi : i < res.size) j (hj : j < res[i].size), res[i][j].toNat ≤ 2 * M + 1 := by
  intro k; induction k with
  | zero =>
    intro idx pos acc res pos' hk hle hbd h
    obtain rfl : idx = sizes.size := by omega
    unfold parseJusticeLitsAux at h
    simp only [Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact hbd
  | succ k ih =>
    intro idx pos acc res pos' hk hle hbd h
    have hlt : idx < sizes.size := by omega
    unfold parseJusticeLitsAux at h; simp only [hlt, ↓reduceDIte] at h
    rcases hl : parseLitSecAux bs M sizes[idx] pos #[] with _ | ⟨lits, pos1⟩ <;>
      simp only [hl] at h; · contradiction
    obtain ⟨_, hl_bd⟩ := parseAigOutsAux_wf hl (fun _ hi => by simp at hi)
    refine ih (idx + 1) pos1 (acc.push lits) res pos' (by omega) hlt (fun i hi j hj => ?_) h
    by_cases hi' : i < acc.size <;> simp only [Array.getElem_push, hi', ↓reduceDIte] at hj ⊢
    · exact hbd i hi' j hj
    · exact hl_bd j hj

private theorem parseAiger19_wf_nFields {bs : List UInt8} {g : Aiger19}
    (h : parseAiger19 bs = some g) : g.Wf ∧ 5 ≤ g.nFields ∧ g.nFields ≤ 9 := by
  unfold parseAiger19 at h; simp only [bind, Option.bind] at h
  rcases hhdr : parseAigerHdr19 bs with _ | ⟨hdr, p1⟩ <;> simp only [hhdr] at h; · contradiction
  rcases hl : parseLatchesAux bs hdr.I hdr.M hdr.L 0 p1 #[] #[] with _ | ⟨lnxt, lrst, p2⟩ <;>
    simp only [hl] at h; · contradiction
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p2 #[] with _ | ⟨outs, p3⟩ <;>
    simp only [ho] at h; · contradiction
  rcases hb : parseLitSecAux bs hdr.M hdr.B p3 #[] with _ | ⟨bad, p4⟩ <;>
    simp only [hb] at h; · contradiction
  rcases hc : parseLitSecAux bs hdr.M hdr.C p4 #[] with _ | ⟨cons, p5⟩ <;>
    simp only [hc] at h; · contradiction
  rcases hjs : parseJusticeSizesAux bs hdr.J p5 #[] with _ | ⟨jSizes, p6⟩ <;>
    simp only [hjs] at h; · contradiction
  rcases hjl : parseJusticeLitsAux bs hdr.M jSizes 0 p6 #[] with _ | ⟨justice, p7⟩ <;>
    simp only [hjl] at h; · contradiction
  rcases hf : parseLitSecAux bs hdr.M hdr.F p7 #[] with _ | ⟨fair, p8⟩ <;>
    simp only [hf] at h; · contradiction
  rcases ha : parseAigAndsAux bs hdr.I hdr.L hdr.A 0 p8 #[] with _ | ⟨ands, p9⟩ <;>
    simp only [ha, Option.some.injEq] at h; · contradiction
  subst h
  rw [parseAigerHdr19_eq_char] at hhdr
  obtain ⟨hm_le, hm_eq, hnf_lo, hnf_hi⟩ := parseHdr19Char_wf hhdr
  obtain ⟨hln_sz, hlr_sz, hln_bd⟩ :=
    parseLatchesAux_wf (hdr.L - 0) 0 p1 #[] #[] lnxt lrst p2 rfl (Nat.zero_le _) rfl rfl
      (fun _ hi => by simp at hi) hl
  obtain ⟨ho_sz, ho_bd⟩ := parseAigOutsAux_wf ho (fun _ hi => by simp at hi)
  obtain ⟨_, hb_bd⟩ := parseAigOutsAux_wf hb (fun _ hi => by simp at hi)
  obtain ⟨_, hc_bd⟩ := parseAigOutsAux_wf hc (fun _ hi => by simp at hi)
  have hj_bd := parseJusticeLitsAux_wf (jSizes.size - 0) 0 p6 #[] justice p7 rfl
    (Nat.zero_le _) (fun _ hi => by simp at hi) hjl
  obtain ⟨_, hf_bd⟩ := parseAigOutsAux_wf hf (fun _ hi => by simp at hi)
  obtain ⟨ha_sz, ha_bd⟩ :=
    parseAigAndsAux_wf (by unfold aigerMaxM at *; omega) (hdr.A - 0) 0 p8 #[] ands p9 rfl
      (Nat.zero_le _) rfl (fun _ hi => by simp at hi) ha
  exact ⟨⟨⟨by dsimp only [AigerSeq.M]; unfold aigerMaxM at hm_le; omega,
    hln_sz, hlr_sz, by simpa using ho_sz, ha_sz,
    fun i hi => by simpa [AigerSeq.M, ← hm_eq] using hln_bd i hi,
    fun j hj => by simpa [AigerSeq.M, ← hm_eq] using ho_bd j hj, ha_bd⟩,
    fun i hi => by simpa [AigerSeq.M, ← hm_eq] using hb_bd i hi,
    fun i hi => by simpa [AigerSeq.M, ← hm_eq] using hc_bd i hi,
    fun i hi j hj => by simpa [AigerSeq.M, ← hm_eq] using hj_bd i hi j hj,
    fun i hi => by simpa [AigerSeq.M, ← hm_eq] using hf_bd i hi⟩, hnf_lo, hnf_hi⟩

private theorem parseAagLatchesGo_wf {bs : List UInt8} {I M : Nat} :
    ∀ (rem idx pos : Nat) (accN resN : Array UInt32) (accR resR : Array LatchReset) (pos' : Nat),
      (∀ i (hi : i < accN.size), accN[i].toNat ≤ 2 * M + 1) →
      parseAagLatchesGo bs I M rem idx pos accN accR = some (resN, resR, pos') →
      resN.size = accN.size + rem ∧ resR.size = accR.size + rem ∧
      (∀ i (hi : i < resN.size), resN[i].toNat ≤ 2 * M + 1)
  | 0, _, pos, accN, resN, accR, resR, pos', hbd, h => by
    simp only [parseAagLatchesGo, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl, hbd⟩
  | rem + 1, idx, pos, accN, resN, accR, resR, pos', hbd, h => by
    unfold parseAagLatchesGo at h; simp only [bind, Option.bind] at h
    rcases hd1 : parseDec bs pos with _ | ⟨llit, pos1⟩ <;> simp only [hd1] at h; · contradiction
    rcases hc1 : parseCh bs pos1 32 with _ | pos2 <;> simp only [hc1] at h; · contradiction
    rcases hd2 : parseDec bs pos2 with _ | ⟨nxt, pos3⟩ <;> simp only [hd2] at h; · contradiction
    split at h; · contradiction
    next hcond =>
    have hpush_bd : ∀ i (hi : i < (accN.push nxt).size),
        (accN.push nxt)[i].toNat ≤ 2 * M + 1 := by
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hcond
      intro i hi; rw [Array.getElem_push]; split
      · exact hbd i ‹_›
      · omega
    split at h <;> try contradiction
    split at h
    · obtain ⟨h1, h2, h3⟩ := parseAagLatchesGo_wf rem (idx + 1) (pos3 + 1)
        (accN.push nxt) resN (accR.push .zero) resR pos' hpush_bd h
      exact ⟨by simp at h1; omega, by simp at h2; omega, h3⟩
    · split at h <;> try contradiction
      rcases hd3 : parseDec bs (pos3 + 1) with _ | ⟨rst, pos4⟩ <;> simp only [hd3] at h
      · contradiction
      rcases hc2 : parseCh bs pos4 10 with _ | pos5 <;> simp only [hc2] at h; · contradiction
      rcases hr : decodeLatchReset (2 * (I + 1 + idx)) rst with _ | r <;> simp only [hr] at h
      · contradiction
      obtain ⟨h1, h2, h3⟩ := parseAagLatchesGo_wf rem (idx + 1) pos5
        (accN.push nxt) resN (accR.push r) resR pos' hpush_bd h
      exact ⟨by simp at h1; omega, by simp at h2; omega, h3⟩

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
    rcases h with ⟨rfl, _⟩; exact ⟨by omega, hwf⟩
  | rem + 1, j, pos, acc, res, pos', hsz, hwf, h => by
    unfold parseAagAndsGo at h; simp only [bind, Option.bind] at h
    rcases hd1 : parseDec bs pos with _ | ⟨lhs, pos1⟩ <;> simp only [hd1] at h; · contradiction
    rcases hc1 : parseCh bs pos1 32 with _ | pos2 <;> simp only [hc1] at h; · contradiction
    rcases hd2 : parseDec bs pos2 with _ | ⟨r0, pos3⟩ <;> simp only [hd2] at h; · contradiction
    rcases hc2 : parseCh bs pos3 32 with _ | pos4 <;> simp only [hc2] at h; · contradiction
    rcases hd3 : parseDec bs pos4 with _ | ⟨r1, pos5⟩ <;> simp only [hd3] at h; · contradiction
    rcases hc3 : parseCh bs pos5 10 with _ | pos6 <;> simp only [hc3] at h; · contradiction
    split at h <;> try contradiction
    next hok =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    let pair := if r1.toNat ≤ r0.toNat then (r1, r0) else (r0, r1)
    obtain ⟨hsz', hwf'⟩ := parseAagAndsGo_wf rem (j + 1) pos6 (acc.push pair) res pos'
      (by simp [hsz])
      (fun i hi => by
        by_cases hlt : i < acc.size <;> simp only [Array.getElem_push, hlt, ↓reduceDIte]
        · exact hwf i hlt
        · obtain rfl : i = j := by simp [hsz] at hi hlt; omega
          dsimp only [pair]; split <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩)
      h
    exact ⟨by omega, hwf'⟩

private theorem parseAag19WithPos_wf {bs : List UInt8} {g : Aiger19} {pos : Nat}
    (h : parseAag19WithPos bs = some (g, pos)) : g.Wf := by
  unfold parseAag19WithPos at h; simp only [bind, Option.bind] at h
  rcases hhdr : parseHdr19Char 97 bs with _ | ⟨hdr, p1⟩ <;> simp only [hhdr] at h; · contradiction
  rcases hi : parseAagInputsGo bs hdr.I 0 p1 with _ | p2 <;> simp only [hi] at h; · contradiction
  rcases hl : parseAagLatchesGo bs hdr.I hdr.M hdr.L 0 p2 #[] #[] with _ | ⟨lnxt, lrst, p3⟩ <;>
    simp only [hl] at h; · contradiction
  rcases ho : parseAigOutsAux bs hdr.M hdr.O p3 #[] with _ | ⟨outs, p4⟩ <;>
    simp only [ho] at h; · contradiction
  rcases hb : parseLitSecAux bs hdr.M hdr.B p4 #[] with _ | ⟨bad, p5⟩ <;>
    simp only [hb] at h; · contradiction
  rcases hc : parseLitSecAux bs hdr.M hdr.C p5 #[] with _ | ⟨cons, p6⟩ <;>
    simp only [hc] at h; · contradiction
  rcases hjs : parseJusticeSizesAux bs hdr.J p6 #[] with _ | ⟨jSizes, p7⟩ <;>
    simp only [hjs] at h; · contradiction
  rcases hjl : parseJusticeLitsAux bs hdr.M jSizes 0 p7 #[] with _ | ⟨justice, p8⟩ <;>
    simp only [hjl] at h; · contradiction
  rcases hf : parseLitSecAux bs hdr.M hdr.F p8 #[] with _ | ⟨fair, p9⟩ <;>
    simp only [hf] at h; · contradiction
  rcases ha : parseAagAndsGo bs hdr.I hdr.L hdr.A 0 p9 #[] with _ | ⟨ands, p10⟩ <;>
    simp only [ha, Option.some.injEq, Prod.mk.injEq] at h; · contradiction
  rcases h with ⟨rfl, rfl⟩
  obtain ⟨hm_le, hm_eq, _, _⟩ := parseHdr19Char_wf hhdr
  obtain ⟨hln_sz, hlr_sz, hln_bd⟩ :=
    parseAagLatchesGo_wf hdr.L 0 p2 #[] lnxt #[] lrst p3 (fun _ hx => by simp at hx) hl
  obtain ⟨ho_sz, ho_bd⟩ := parseAigOutsAux_wf ho (fun _ hx => by simp at hx)
  obtain ⟨_, hb_bd⟩ := parseAigOutsAux_wf hb (fun _ hx => by simp at hx)
  obtain ⟨_, hc_bd⟩ := parseAigOutsAux_wf hc (fun _ hx => by simp at hx)
  have hjl_bd := parseJusticeLitsAux_wf (jSizes.size - 0) 0 p7 #[] justice p8 rfl
    (Nat.zero_le _) (fun _ hx => by simp at hx) hjl
  obtain ⟨_, hf_bd⟩ := parseAigOutsAux_wf hf (fun _ hx => by simp at hx)
  obtain ⟨ha_sz, ha_wf⟩ := parseAagAndsGo_wf hdr.A 0 p9 #[] ands p10 rfl
    (fun _ hx => by simp at hx) ha
  exact ⟨⟨by dsimp only [AigerSeq.M]; unfold aigerMaxM at hm_le; omega,
    by simpa using hln_sz, by simpa using hlr_sz, by simpa using ho_sz, by simpa using ha_sz,
    fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using hln_bd i hlt,
    fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using ho_bd i hlt, ha_wf⟩,
    fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using hb_bd i hlt,
    fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using hc_bd i hlt,
    fun i hlt j hj => by simpa [AigerSeq.M, ← hm_eq] using hjl_bd i hlt j hj,
    fun i hlt => by simpa [AigerSeq.M, ← hm_eq] using hf_bd i hlt⟩

private theorem parseAiger19_eq_withPos (bs : List UInt8) :
    parseAiger19 bs = (parseAiger19WithPos bs).map Prod.fst := by
  unfold parseAiger19 parseAiger19WithPos; simp only [bind, Option.bind]
  cases parseAigerHdr19 bs <;> simp
  cases parseLatchesAux bs _ _ _ _ _ _ _ <;> simp
  cases parseAigOutsAux bs _ _ _ _ <;> simp
  repeat (cases parseLitSecAux bs _ _ _ _ <;> simp)
  cases parseJusticeSizesAux bs _ _ _ <;> simp
  cases parseJusticeLitsAux bs _ _ _ _ _ <;> simp
  cases parseLitSecAux bs _ _ _ _ <;> simp
  cases parseAigAndsAux bs _ _ _ _ _ _ <;> simp

public section

/-- Every successfully parsed `Aiger19` is well-formed (`g.Wf`). -/
theorem parseAiger19_wf {bs : List UInt8} {g : Aiger19}
    (h : parseAiger19 bs = some g) : g.Wf :=
  (parseAiger19_wf_nFields h).1

/-- Parsed `Aiger19` always records `5 ≤ g.nFields ≤ 9`. -/
theorem parseAiger19_nFields {bs : List UInt8} {g : Aiger19}
    (h : parseAiger19 bs = some g) : 5 ≤ g.nFields ∧ g.nFields ≤ 9 :=
  (parseAiger19_wf_nFields h).2

/-- Every `Aiger19` accepted by `parseAag19` is well-formed (`g.Wf`). -/
theorem parseAag19_wf {bs : List UInt8} {g : Aiger19} (h : parseAag19 bs = some g) : g.Wf := by
  unfold parseAag19 at h
  rcases hp : parseAag19WithPos bs with _ | ⟨g', pos⟩ <;> simp [hp] at h
  subst h; exact parseAag19WithPos_wf hp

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
  rcases hp : parseAnyAiger19WithPos bs with _ | ⟨g', pos⟩; · simp [hp] at h
  simp only [hp, Option.map_some, Option.some.injEq] at h
  subst h; exact parseAnyAiger19WithPos_wf hp

/-- Project `parseAnyAiger19` from `parseAnyAiger19WithSyms`. -/
theorem parseAnyAiger19_of_withSyms {bs : List UInt8} {g : Aiger19} {syms : AigerSymTable}
    (hs : parseAnyAiger19WithSyms bs = some (g, syms)) : parseAnyAiger19 bs = some g := by
  unfold parseAnyAiger19WithSyms at hs; simp only [bind, Option.bind] at hs
  rcases hp : parseAnyAiger19WithPos bs with _ | ⟨g', pos⟩ <;> simp only [hp] at hs
  · contradiction
  rcases hst : parseAigerSymTable bs pos g'.base.I g'.base.L g'.base.O with _ | _ <;>
    simp only [hst, Option.some.injEq, Prod.mk.injEq] at hs; · contradiction
  rcases hs with ⟨rfl, _⟩; simp [parseAnyAiger19, hp]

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
    obtain ⟨hlt0, hb0, rfl⟩ := parseCh_elim hc0
    obtain ⟨hlt1, hb1, rfl⟩ := parseCh_elim hc1
    obtain ⟨hlt2, hb2, _⟩ := parseCh_elim hc2
    rcases bs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
    · simp at hlt0
    · simp at hlt1
    · simp at hlt2
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1 hb2
      subst hb0 hb1 hb2; exact ⟨rest, rfl⟩
  obtain ⟨rest, rfl⟩ := hfx
  change (parseAiger19WithPos (97 :: 105 :: 103 :: rest)).map Prod.fst = some g
  rw [← parseAiger19_eq_withPos]; exact h

end

/-! ## 5. Canonical ASCII Decimal, LEB128 Varint, & Binary AIGER Encoders + Round-Trips -/

section Encoders
@[expose] public section

/-- Extract decimal digits of `n` in reverse (least-significant first), using at most `fuel + 1`
digits. -/
def toDigitsRev : Nat → Nat → List Nat
  | 0, n => [n % 10]
  | fuel + 1, n =>
    if n < 10 then [n]
    else (n % 10) :: toDigitsRev fuel (n / 10)

/-- Fold decimal digits left-to-right from accumulator `v`. -/
def valOfDigits (v : Nat) : List Nat → Nat
  | [] => v
  | d :: ds => valOfDigits (v * 10 + d) ds

/-- Canonical ASCII decimal byte representation of `n` (`"0"` .. `"4294967295"`). -/
def encodeDec (n : Nat) : List UInt8 :=
  (toDigitsRev 9 n).reverse.map fun d => UInt8.ofNat (48 + d)

/-- Encode `x` in 7-bit unsigned LEB128 using at most `fuel + 1` bytes. -/
def encodeVarintAux : Nat → Nat → List UInt8
  | 0, x => [UInt8.ofNat (x % 128)]
  | fuel + 1, x =>
    if x < 128 then [UInt8.ofNat x]
    else UInt8.ofNat ((x % 128) + 128) :: encodeVarintAux fuel (x / 128)

/-- Canonical 32-bit LEB128 varint encoder (`1..5` bytes). -/
def encodeVarint (n : Nat) : List UInt8 :=
  encodeVarintAux 4 n

/-- Structurally recursive encoder for `k` latches starting at index `idx`. -/
def encodeLatchesGo (I : Nat) (lnxt : Array UInt32) (lrst : Array LatchReset) :
    Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, idx =>
    let nxt := lnxt.getD idx 0
    let line := match lrst.getD idx .zero with
      | .zero => encodeDec nxt.toNat ++ [10]
      | .one => encodeDec nxt.toNat ++ [32] ++ encodeDec 1 ++ [10]
      | .undef => encodeDec nxt.toNat ++ [32] ++ encodeDec (2 * (I + 1 + idx)) ++ [10]
    line ++ encodeLatchesGo I lnxt lrst k (idx + 1)

/-- Encode a list of `UInt32` literals as `"<lit>\n"` lines. -/
def encodeLitLines : List UInt32 → List UInt8
  | [] => []
  | l :: ls => (encodeDec l.toNat ++ [10]) ++ encodeLitLines ls

/-- Encode `A` delta-coded AND gates (`ands[j] = (r1, r0)` with `r1 ≤ r0 < 2*(I+L+1+j)`). -/
def encodeAndsAux (I L : Nat) : Nat → List (UInt32 × UInt32) → List UInt8
  | _, [] => []
  | j, (r1, r0) :: rest =>
    let lhs := 2 * (I + L + 1 + j)
    encodeVarint (lhs - r0.toNat) ++ encodeVarint (r0.toNat - r1.toNat) ++
      encodeAndsAux I L (j + 1) rest

/-- Encode 5-field binary AIGER 1.0 header `"aig M I L O A\n"`. -/
def encodeAigerHdr (M I L O A : Nat) : List UInt8 :=
  [97, 105, 103, 32] ++ encodeDec M ++ [32] ++ encodeDec I ++ [32] ++
  encodeDec L ++ [32] ++ encodeDec O ++ [32] ++ encodeDec A ++ [10]

/-- Canonical binary AIGER 1.0 encoder (`5`-field header, latches, outputs, delta ANDs). -/
def encodeAigerSeq (g : AigerSeq) : List UInt8 :=
  encodeAigerHdr g.M g.I g.L g.O g.A ++
  encodeLatchesGo g.I g.latchNext g.latchReset g.L 0 ++
  encodeLitLines g.outs.toList ++
  encodeAndsAux g.I g.L 0 g.ands.toList

end
end Encoders

private theorem getElem_mid {α : Type} (pre post : List α) (x : α)
    (h : pre.length < (pre ++ x :: post).length) :
    (pre ++ x :: post)[pre.length]'h = x := by
  rw [List.getElem_append_right (Nat.le_refl _)]; simp

private theorem getElem_mid_append {α : Type} (pre post : List α) (x : α)
    (h : pre.length < (pre ++ [x] ++ post).length) :
    (pre ++ [x] ++ post)[pre.length]'h = x := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]; simp

private theorem parseCh_at_prefix (pre post : List UInt8) (c : UInt8) :
    parseCh (pre ++ c :: post) pre.length c = some (pre.length + 1) := by
  unfold parseCh
  have hlt : pre.length < (pre ++ c :: post).length := by simp
  simp only [hlt, ↓reduceDIte, getElem_mid, beq_self_eq_true, ↓reduceIte]

private theorem valOfDigits_append (v : Nat) (xs ys : List Nat) :
    valOfDigits v (xs ++ ys) = valOfDigits (valOfDigits v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons x rest ih => exact ih (v * 10 + x)

private theorem valOfDigits_ge (v : Nat) : ∀ ds : List Nat, v ≤ valOfDigits v ds
  | [] => Nat.le_refl v
  | d :: ds => Nat.le_trans (by omega) (valOfDigits_ge (v * 10 + d) ds)

private theorem toDigitsRev_props :
    ∀ (fuel n : Nat), n < 10 ^ (fuel + 1) →
      1 ≤ (toDigitsRev fuel n).length ∧
      (toDigitsRev fuel n).length ≤ fuel + 1 ∧
      (∀ d ∈ toDigitsRev fuel n, d < 10) ∧
      valOfDigits 0 (toDigitsRev fuel n).reverse = n
  | 0, n, hn => by
    simp only [Nat.zero_add, Nat.pow_one] at hn
    simp [toDigitsRev, valOfDigits, Nat.mod_eq_of_lt hn, hn]
  | fuel + 1, n, hn => by
    unfold toDigitsRev
    by_cases h10 : n < 10
    · simp [h10, valOfDigits]
    · simp only [h10, ↓reduceIte, List.length_cons, List.reverse_cons]
      have hpow : 10 ^ (fuel + 1 + 1) = 10 ^ (fuel + 1) * 10 := by rw [Nat.pow_succ]
      obtain ⟨hl1, hl2, hall, hval⟩ := toDigitsRev_props fuel (n / 10) (by omega)
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hm
        · exact Nat.mod_lt n (by decide)
        · exact hall d hm
      · rw [valOfDigits_append, hval]; dsimp only [valOfDigits]
        have := Nat.div_add_mod n 10; omega

private theorem parseDecAux_digits (pre post : List UInt8) (c : UInt8)
    (hc : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) :
    ∀ (ds : List Nat) (v nd : Nat),
      (∀ d ∈ ds, d < 10) →
      0 < nd + ds.length →
      nd + ds.length ≤ 10 →
      valOfDigits v ds < 2 ^ 32 →
      parseDecAux (pre ++ ds.map (fun d => UInt8.ofNat (48 + d)) ++ c :: post)
        pre.length v nd =
        some (UInt32.ofNat (valOfDigits v ds), pre.length + ds.length)
  | [], v, nd, _, hpos, _, _ => by
    simp only [List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] at hpos ⊢
    rw [parseDecAux_step]
    have hlt : pre.length < (pre ++ c :: post).length := by simp
    simp only [hlt, ↓reduceDIte, getElem_mid]
    have hdig_f : (decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)) = false := by
      by_cases h1 : 48 ≤ c.toNat
      · simp [decide_eq_false (fun h2 : c.toNat ≤ 57 => hc ⟨h1, h2⟩)]
      · simp [decide_eq_false h1]
    simp [hdig_f, beq_false_of_ne (by omega : nd ≠ 0), valOfDigits]
  | d :: ds, v, nd, hall, _, hnd10, hv32 => by
    have hd10 : d < 10 := hall d (by simp)
    have hrest : ∀ x ∈ ds, x < 10 := fun x hx => hall x (by simp [hx])
    simp only [List.map_cons, List.length_cons] at hnd10 ⊢
    let db : UInt8 := UInt8.ofNat (48 + d)
    have hdb_nat : db.toNat = 48 + d := by dsimp only [db]; rw [UInt8.toNat_ofNat']; omega
    let dsBytes := List.map (fun d => UInt8.ofNat (48 + d)) ds
    change parseDecAux (pre ++ (db :: dsBytes) ++ c :: post) pre.length v nd = _
    have hassoc0 : pre ++ (db :: dsBytes) ++ c :: post = pre ++ db :: (dsBytes ++ c :: post) := by
      simp only [List.append_assoc, List.cons_append]
    rw [hassoc0, parseDecAux_step]
    have hlt : pre.length < (pre ++ db :: (dsBytes ++ c :: post)).length := by simp
    simp only [hlt, ↓reduceDIte, getElem_mid, hdb_nat]
    have hdig_t : (decide (48 ≤ 48 + d) && decide (48 + d ≤ 57)) = true := by
      rw [Bool.and_eq_true]; exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    simp only [hdig_t, ↓reduceIte, show 48 + d - 48 = d by omega]
    have hv_step_le : v * 10 + d ≤ valOfDigits (v * 10 + d) ds := valOfDigits_ge _ ds
    dsimp only [valOfDigits] at hv32
    have hov_f : (decide (10 < nd + 1) || decide (0xFFFFFFFF < v * 10 + d)) = false := by
      rw [Bool.or_eq_false_iff]; exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
    simp only [hov_f, Bool.false_eq_true, ↓reduceIte]
    have hrew : pre ++ db :: (dsBytes ++ c :: post) = (pre ++ [db]) ++ dsBytes ++ c :: post := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hlen_pre1 : (pre ++ [db]).length = pre.length + 1 := by simp
    rw [hrew, ← hlen_pre1,
      parseDecAux_digits (pre ++ [db]) post c hc ds (v * 10 + d) (nd + 1) hrest
        (by omega) (by omega) hv32, hlen_pre1]
    simp only [valOfDigits, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem parseDec_encodeDec (pre post : List UInt8) (c : UInt8)
    (hc : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) (n : Nat) (hn : n < 2 ^ 32) :
    parseDec (pre ++ encodeDec n ++ c :: post) pre.length =
      some (UInt32.ofNat n, pre.length + (encodeDec n).length) ∧
    parseCh (pre ++ encodeDec n ++ c :: post) (pre.length + (encodeDec n).length) c =
      some (pre.length + (encodeDec n).length + 1) := by
  obtain ⟨hl1, hl2, hall, hval⟩ := toDigitsRev_props 9 n (by omega)
  have hall_rev : ∀ d ∈ (toDigitsRev 9 n).reverse, d < 10 :=
    fun d hd => hall d (List.mem_reverse.mp hd)
  have hdec := parseDecAux_digits pre post c hc (toDigitsRev 9 n).reverse 0 0 hall_rev
    (by simp; omega) (by simp; omega) (by rw [hval]; exact hn)
  rw [hval] at hdec
  refine ⟨by simpa [parseDec, encodeDec] using hdec, ?_⟩
  rw [show pre.length + (encodeDec n).length = (pre ++ encodeDec n).length by simp]
  exact parseCh_at_prefix (pre ++ encodeDec n) post c

private theorem fin128_term_props : ∀ r : Fin 128,
    (UInt8.ofNat r.val).toNat &&& 0x7F = r.val ∧
    ((UInt8.ofNat r.val).toNat &&& 0x80 == 0) = true := by decide

private theorem fin128_cont_props : ∀ r : Fin 128,
    (UInt8.ofNat (r.val + 128)).toNat &&& 0x7F = r.val ∧
    ((UInt8.ofNat (r.val + 128)).toNat &&& 0x80 == 0) = false := by decide

private theorem nat_split_mod128 (y i : Nat) :
    ((y % 128) <<< (7 * i)) ||| ((y / 128) <<< (7 * (i + 1))) = y <<< (7 * i) := by
  have h7f : y % 128 = y &&& 0x7F := by
    rw [show (0x7F : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [h7f, show y / 128 = y >>> 7 by rw [Nat.shiftRight_eq_div_pow]]
  apply Nat.eq_of_testBit_eq; intro b
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hb : 7 * i ≤ b
  · by_cases h7 : b - 7 * i < 7
    · have h127 : (0x7F : Nat).testBit (b - 7 * i) = true := by
        have hk : b - 7 * i = 0 ∨ b - 7 * i = 1 ∨ b - 7 * i = 2 ∨ b - 7 * i = 3 ∨
            b - 7 * i = 4 ∨ b - 7 * i = 5 ∨ b - 7 * i = 6 := by omega
        rcases hk with h | h | h | h | h | h | h <;> rw [h] <;> decide
      simp [hb, h127, show ¬ (b ≥ 7 * (i + 1)) by omega]
    · have h127 : (0x7F : Nat).testBit (b - 7 * i) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 7 ≤ b - 7 * i); omega)]
        decide
      simp [hb, h127, show b ≥ 7 * (i + 1) by omega,
        show 7 + (b - 7 * (i + 1)) = b - 7 * i by omega]
  · simp [hb, show ¬ (b ≥ 7 * (i + 1)) by omega]

private theorem parseVarintAux_encodeVarintAux (post : List UInt8) :
    ∀ (k : Nat) (pre : List UInt8) (acc y i : Nat),
      i + k = 4 →
      y < 2 ^ (7 * (k + 1)) →
      acc ||| (y <<< (7 * i)) < 2 ^ 32 →
      parseVarintAux (pre ++ encodeVarintAux k y ++ post) pre.length acc i =
        some (UInt32.ofNat (acc ||| (y <<< (7 * i))),
          pre.length + (encodeVarintAux k y).length)
  | 0, pre, acc, y, i, hik, hy, htot => by
    simp only [Nat.zero_add, Nat.mul_one] at hy
    obtain ⟨h7f, h80⟩ := fin128_term_props ⟨y, hy⟩
    dsimp only [Fin.val_mk] at h7f h80
    dsimp only [encodeVarintAux]
    rw [Nat.mod_eq_of_lt hy, parseVarintAux_step]
    simp only [show i < 5 by omega, ↓reduceIte,
      show pre.length < (pre ++ [UInt8.ofNat y] ++ post).length by simp, ↓reduceDIte,
      getElem_mid_append, h7f, h80, show ¬ (0xFFFFFFFF < acc ||| (y <<< (7 * i))) by omega,
      List.length_singleton]
  | k + 1, pre, acc, y, i, hik, hy, htot => by
    unfold encodeVarintAux
    by_cases hy128 : y < 128
    · obtain ⟨h7f, h80⟩ := fin128_term_props ⟨y, hy128⟩
      dsimp only [Fin.val_mk] at h7f h80
      simp only [hy128, ↓reduceIte]
      rw [parseVarintAux_step]
      simp only [show i < 5 by omega, ↓reduceIte,
        show pre.length < (pre ++ [UInt8.ofNat y] ++ post).length by simp, ↓reduceDIte,
        getElem_mid_append, h7f, h80, show ¬ (0xFFFFFFFF < acc ||| (y <<< (7 * i))) by omega,
        List.length_singleton]
    · simp only [hy128, ↓reduceIte]
      obtain ⟨h7f, h80⟩ := fin128_cont_props ⟨y % 128, Nat.mod_lt y (by decide)⟩
      dsimp only [Fin.val_mk] at h7f h80
      let b0 := UInt8.ofNat (y % 128 + 128)
      let restBs := encodeVarintAux k (y / 128)
      change parseVarintAux (pre ++ (b0 :: restBs) ++ post) pre.length acc i = _
      have hassoc0 : pre ++ (b0 :: restBs) ++ post = pre ++ b0 :: (restBs ++ post) := by
        simp only [List.append_assoc, List.cons_append]
      rw [hassoc0, parseVarintAux_step]
      simp only [show i < 5 by omega, ↓reduceIte,
        show pre.length < (pre ++ b0 :: (restBs ++ post)).length by simp, ↓reduceDIte, getElem_mid]
      dsimp only [b0] at h7f h80 ⊢
      rw [h7f, h80]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hrew : pre ++ UInt8.ofNat (y % 128 + 128) :: (restBs ++ post) =
          (pre ++ [UInt8.ofNat (y % 128 + 128)]) ++ restBs ++ post := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen1 : (pre ++ [UInt8.ofNat (y % 128 + 128)]).length = pre.length + 1 := by simp
      have hpow : 2 ^ (7 * (k + 1 + 1)) = 128 * 2 ^ (7 * (k + 1)) := by
        rw [show 7 * (k + 1 + 1) = 7 + 7 * (k + 1) by omega, Nat.pow_add]
      have hor_assoc :
          (acc ||| ((y % 128) <<< (7 * i))) ||| ((y / 128) <<< (7 * (i + 1))) =
            acc ||| (y <<< (7 * i)) := by rw [Nat.or_assoc, nat_split_mod128]
      dsimp only [restBs] at hrew ⊢
      rw [hrew, ← hlen1,
        parseVarintAux_encodeVarintAux post k (pre ++ [UInt8.ofNat (y % 128 + 128)])
          (acc ||| ((y % 128) <<< (7 * i))) (y / 128) (i + 1) (by omega) (by omega)
          (by rw [hor_assoc]; exact htot),
        hor_assoc, hlen1]
      simp only [List.length_cons, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem parseVarint_encodeVarint (pre post : List UInt8) (n : Nat) (hn : n < 2 ^ 32) :
    parseVarint (pre ++ encodeVarint n ++ post) pre.length =
      some (UInt32.ofNat n, pre.length + (encodeVarint n).length) := by
  have h := parseVarintAux_encodeVarintAux post 4 pre 0 n 0 rfl (by omega) (by simpa using hn)
  simpa [parseVarint, encodeVarint] using h

private theorem not_digit_10 : ¬ (48 ≤ (10 : UInt8).toNat ∧ (10 : UInt8).toNat ≤ 57) := by decide
private theorem not_digit_32 : ¬ (48 ≤ (32 : UInt8).toNat ∧ (32 : UInt8).toNat ≤ 57) := by decide

private theorem parseAigOutsAux_encodeLitLines (M : Nat) :
    ∀ (ls : List UInt32) (pre post : List UInt8) (acc : Array UInt32),
      (∀ l ∈ ls, l.toNat ≤ 2 * M + 1) →
      2 * M + 1 < 2 ^ 32 →
      parseAigOutsAux (pre ++ encodeLitLines ls ++ post) M ls.length pre.length acc =
        some (acc ++ ls.toArray, pre.length + (encodeLitLines ls).length)
  | [], pre, post, acc, _, _ => by
    simp only [encodeLitLines, List.append_nil, List.length_nil, parseAigOutsAux, Nat.add_zero]
    have hempty : ([] : List UInt32).toArray = #[] := rfl
    rw [hempty, Array.append_empty]
  | l :: ls, pre, post, acc, hbd, hM32 => by
    have hl_bd : l.toNat ≤ 2 * M + 1 := hbd l (by simp)
    have hls_bd : ∀ x ∈ ls, x.toNat ≤ 2 * M + 1 := fun x hx => hbd x (by simp [hx])
    dsimp only [encodeLitLines, List.length_cons]; unfold parseAigOutsAux
    have hrew1 : pre ++ ((encodeDec l.toNat ++ [10]) ++ encodeLitLines ls) ++ post =
        pre ++ encodeDec l.toNat ++ 10 :: (encodeLitLines ls ++ post) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨hd, hc⟩ := parseDec_encodeDec pre (encodeLitLines ls ++ post) 10 not_digit_10
      l.toNat (by omega)
    rw [hrew1, hd, UInt32.ofNat_toNat]
    simp only [show ¬ (2 * M + 1 < l.toNat) by omega, ↓reduceIte, hc]
    have hrew2 : pre ++ encodeDec l.toNat ++ 10 :: (encodeLitLines ls ++ post) =
        (pre ++ encodeDec l.toNat ++ [10]) ++ encodeLitLines ls ++ post := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hlen1 : (pre ++ encodeDec l.toNat ++ [10]).length =
        pre.length + (encodeDec l.toNat).length + 1 := by
      simp only [List.length_append, List.length_singleton]
    rw [hrew2, ← hlen1,
      parseAigOutsAux_encodeLitLines M ls (pre ++ encodeDec l.toNat ++ [10]) post
        (acc.push l) hls_bd hM32,
      show acc.push l ++ ls.toArray = acc ++ (l :: ls).toArray from
        Array.toList_inj.mp (by simp [Array.toList_append]), hlen1]
    simp only [List.length_append, List.length_singleton, Option.some.injEq, Prod.mk.injEq,
      true_and]; omega

private theorem parseLatchesAux_encodeLatchesGo (I M L : Nat)
    (lnxt : Array UInt32) (lrst : Array LatchReset)
    (hszN : lnxt.size = L) (hszR : lrst.size = L)
    (hbd : ∀ i (hi : i < lnxt.size), lnxt[i].toNat ≤ 2 * M + 1)
    (hIL : I + L ≤ M) (hM32 : 2 * M + 1 < 2 ^ 32) :
    ∀ (k idx : Nat) (pre post : List UInt8) (accN : Array UInt32) (accR : Array LatchReset),
      idx + k = L →
      parseLatchesAux (pre ++ encodeLatchesGo I lnxt lrst k idx ++ post) I M L idx
        pre.length accN accR =
        some (accN ++ (lnxt.toList.drop idx).toArray,
              accR ++ (lrst.toList.drop idx).toArray,
              pre.length + (encodeLatchesGo I lnxt lrst k idx).length)
  | 0, idx, pre, post, accN, accR, hik => by
    obtain rfl : idx = L := by omega
    dsimp only [encodeLatchesGo]
    rw [List.append_nil, parseLatchesAux_step,
      show lnxt.toList.drop idx = [] by simp [← hszN],
      show lrst.toList.drop idx = [] by simp [← hszR]]
    simp
  | k + 1, idx, pre, post, accN, accR, hik => by
    have hlt : idx < L := by omega
    have hltN : idx < lnxt.size := by omega
    have hltR : idx < lrst.size := by omega
    dsimp only [encodeLatchesGo]
    rw [aig_array_getD_eq_getElem hltN, aig_array_getD_eq_getElem hltR]
    let tailBs := encodeLatchesGo I lnxt lrst k (idx + 1)
    have hnxt_bd : lnxt[idx].toNat ≤ 2 * M + 1 := hbd idx hltN
    have hnot_gt : ¬ (2 * M + 1 < lnxt[idx].toNat) := by omega
    have hdropN : accN.push lnxt[idx] ++ (lnxt.toList.drop (idx + 1)).toArray =
        accN ++ (lnxt.toList.drop idx).toArray := by
      have hltL : idx < lnxt.toList.length := by simpa using hltN
      exact Array.toList_inj.mp (by simp [Array.toList_append, List.drop_eq_getElem_cons hltL])
    have hdropR (r : LatchReset) (hr : r = lrst[idx]) :
        accR.push r ++ (lrst.toList.drop (idx + 1)).toArray =
        accR ++ (lrst.toList.drop idx).toArray := by
      subst hr; have hltL : idx < lrst.toList.length := by simpa using hltR
      exact Array.toList_inj.mp (by simp [Array.toList_append, List.drop_eq_getElem_cons hltL])
    have hSpaceCase (r : LatchReset) (rv : Nat) (hr : lrst[idx] = r) (hrv32 : rv < 2 ^ 32)
        (hlr : (if UInt32.ofNat rv == 0 then some LatchReset.zero
                else if UInt32.ofNat rv == 1 then some LatchReset.one
                else if (UInt32.ofNat rv).toNat == 2 * (I + 1 + idx) then some LatchReset.undef
                else none) = some r) :
        parseLatchesAux (pre ++ ((encodeDec lnxt[idx].toNat ++ [32] ++ encodeDec rv ++ [10]) ++
          tailBs) ++ post) I M L idx pre.length accN accR =
        some (accN ++ (lnxt.toList.drop idx).toArray,
              accR ++ (lrst.toList.drop idx).toArray,
              pre.length + ((encodeDec lnxt[idx].toNat ++ [32] ++ encodeDec rv ++ [10]) ++
                tailBs).length) := by
      rw [parseLatchesAux_step]; simp only [hlt, ↓reduceIte]
      let rest1 := encodeDec rv ++ [10] ++ tailBs ++ post
      have hrew1 : pre ++ ((encodeDec lnxt[idx].toNat ++ [32] ++ encodeDec rv ++ [10]) ++
          tailBs) ++ post = pre ++ encodeDec lnxt[idx].toNat ++ 32 :: rest1 := by
        dsimp only [rest1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨hd1, _⟩ := parseDec_encodeDec pre rest1 32 not_digit_32 lnxt[idx].toNat (by omega)
      rw [hrew1, hd1]; dsimp (config := { zeta := false }) only []
      rw [UInt32.ofNat_toNat]; simp only [hnot_gt, ↓reduceIte]
      have hp1_eq : pre.length + (encodeDec lnxt[idx].toNat).length =
          (pre ++ encodeDec lnxt[idx].toNat).length := by simp
      have hp1_lt : (pre ++ encodeDec lnxt[idx].toNat).length <
          (pre ++ encodeDec lnxt[idx].toNat ++ 32 :: rest1).length := by simp
      rw [hp1_eq]; simp only [hp1_lt, ↓reduceDIte, getElem_mid]
      simp only [show ((32 : UInt8) == 10) = false by decide, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte]
      let pre2 := pre ++ encodeDec lnxt[idx].toNat ++ [32]
      have hpre2_len : pre2.length = (pre ++ encodeDec lnxt[idx].toNat).length + 1 := by
        dsimp only [pre2]; rw [List.length_append, List.length_singleton]
      have hrew2 : (pre ++ encodeDec lnxt[idx].toNat) ++ 32 :: rest1 =
          pre2 ++ encodeDec rv ++ 10 :: (tailBs ++ post) := by
        dsimp only [pre2, rest1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨hd2, hc2⟩ := parseDec_encodeDec pre2 (tailBs ++ post) 10 not_digit_10 rv hrv32
      rw [hrew2, ← hpre2_len, hd2]; dsimp (config := { zeta := false }) only []
      rw [hc2]; dsimp (config := { zeta := false }) only []
      rw [hlr]; dsimp (config := { zeta := false }) only []
      let pre3 := pre2 ++ encodeDec rv ++ [10]
      have hrew3 : pre2 ++ encodeDec rv ++ 10 :: (tailBs ++ post) = pre3 ++ tailBs ++ post := by
        dsimp only [pre3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen3 : pre3.length = pre2.length + (encodeDec rv).length + 1 := by
        dsimp only [pre3]; simp only [List.length_append, List.length_singleton]
      rw [hrew3, ← hlen3,
        parseLatchesAux_encodeLatchesGo I M L lnxt lrst hszN hszR hbd hIL hM32 k (idx + 1)
          pre3 post (accN.push lnxt[idx]) (accR.push r) (by omega),
        hdropN, hdropR r hr.symm, hlen3, hpre2_len, ← hp1_eq]
      dsimp only [tailBs]
      simp only [List.length_append, List.length_singleton, Option.some.injEq, Prod.mk.injEq,
        true_and]; omega
    cases hr : lrst[idx] with
    | zero =>
      dsimp only; rw [parseLatchesAux_step]; simp only [hlt, ↓reduceIte]
      have hrew1 : pre ++ ((encodeDec lnxt[idx].toNat ++ [10]) ++ tailBs) ++ post =
          pre ++ encodeDec lnxt[idx].toNat ++ 10 :: (tailBs ++ post) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨hd, _⟩ := parseDec_encodeDec pre (tailBs ++ post) 10 not_digit_10
        lnxt[idx].toNat (by omega)
      rw [hrew1, hd]; dsimp (config := { zeta := false }) only []
      rw [UInt32.ofNat_toNat]; simp only [hnot_gt, ↓reduceIte]
      have hp1_eq : pre.length + (encodeDec lnxt[idx].toNat).length =
          (pre ++ encodeDec lnxt[idx].toNat).length := by simp
      have hp1_lt : (pre ++ encodeDec lnxt[idx].toNat).length <
          (pre ++ encodeDec lnxt[idx].toNat ++ 10 :: (tailBs ++ post)).length := by simp
      rw [hp1_eq]; simp only [hp1_lt, ↓reduceDIte, getElem_mid, beq_self_eq_true, ↓reduceIte]
      have hrew2 : (pre ++ encodeDec lnxt[idx].toNat) ++ 10 :: (tailBs ++ post) =
          (pre ++ encodeDec lnxt[idx].toNat ++ [10]) ++ tailBs ++ post := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen2 : (pre ++ encodeDec lnxt[idx].toNat ++ [10]).length =
          (pre ++ encodeDec lnxt[idx].toNat).length + 1 := by
        rw [List.length_append, List.length_singleton]
      rw [hrew2, ← hlen2,
        parseLatchesAux_encodeLatchesGo I M L lnxt lrst hszN hszR hbd hIL hM32 k (idx + 1)
          (pre ++ encodeDec lnxt[idx].toNat ++ [10]) post (accN.push lnxt[idx])
          (accR.push .zero) (by omega),
        hdropN, hdropR .zero hr.symm, hlen2, ← hp1_eq]
      simp only [List.length_append, List.length_singleton, Option.some.injEq, Prod.mk.injEq,
        true_and]; omega
    | one =>
      exact hSpaceCase .one 1 hr (by decide) (by
        simp only [show (UInt32.ofNat 1 == 0) = false by decide,
          show (UInt32.ofNat 1 == 1) = true by decide, Bool.false_eq_true, ↓reduceIte])
    | undef =>
      have hu32 : 2 * (I + 1 + idx) < 2 ^ 32 := by omega
      have hu_nat : (UInt32.ofNat (2 * (I + 1 + idx))).toNat = 2 * (I + 1 + idx) := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hu32]
      refine hSpaceCase .undef (2 * (I + 1 + idx)) hr hu32 ?_
      have h0 : (UInt32.ofNat (2 * (I + 1 + idx)) == 0) = false :=
        beq_false_of_ne fun h => by
          have := congrArg UInt32.toNat h
          rw [hu_nat, show (0 : UInt32).toNat = 0 from rfl] at this; omega
      have h1 : (UInt32.ofNat (2 * (I + 1 + idx)) == 1) = false :=
        beq_false_of_ne fun h => by
          have := congrArg UInt32.toNat h
          rw [hu_nat, show (1 : UInt32).toNat = 1 from rfl] at this; omega
      simp only [h0, h1, hu_nat, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem parseAigAndsAux_encodeAndsAux (I L total : Nat) (ands : Array (UInt32 × UInt32))
    (hsz : ands.size = total)
    (hwf : ∀ j (hj : j < ands.size),
      (ands[j].1 >>> 1).toNat < I + L + 1 + j ∧
      (ands[j].2 >>> 1).toNat < I + L + 1 + j ∧
      ands[j].1.toNat ≤ ands[j].2.toNat)
    (h32 : 2 * (I + L + total) < 2 ^ 32) :
    ∀ (k j : Nat) (pre post : List UInt8) (acc : Array (UInt32 × UInt32)),
      j + k = total →
      parseAigAndsAux (pre ++ encodeAndsAux I L j (ands.toList.drop j) ++ post)
        I L total j pre.length acc =
        some (acc ++ (ands.toList.drop j).toArray,
              pre.length + (encodeAndsAux I L j (ands.toList.drop j)).length)
  | 0, j, pre, post, acc, hjk => by
    obtain rfl : j = total := by omega
    rw [show ands.toList.drop j = [] by simp [← hsz]]
    dsimp only [encodeAndsAux]
    rw [List.append_nil, parseAigAndsAux_step]
    simp only [Nat.lt_irrefl, ↓reduceIte, List.length_nil, Nat.add_zero]
    have heA : ([] : List (UInt32 × UInt32)).toArray = #[] := rfl
    rw [heA, Array.append_empty]
  | k + 1, j, pre, post, acc, hjk => by
    have hlt : j < total := by omega
    have hltA : j < ands.size := by omega
    have hltL : j < ands.toList.length := by simpa using hltA
    rw [show ands.toList.drop j = ands[j] :: ands.toList.drop (j + 1) from
      by simpa using (List.drop_eq_getElem_cons hltL)]
    rcases hg : ands[j] with ⟨r1, r0⟩
    dsimp only [encodeAndsAux]
    have hwf_j := hwf j hltA; rw [hg] at hwf_j
    have hr0_lt : r0.toNat < 2 * (I + L + 1 + j) := by
      have hdiv : (r0 >>> 1).toNat < I + L + 1 + j := hwf_j.2.1
      rw [u32_lsr1_toNat] at hdiv; omega
    have hr1_le : r1.toNat ≤ r0.toNat := hwf_j.2.2
    have hd0_32 : 2 * (I + L + 1 + j) - r0.toNat < 2 ^ 32 := by omega
    have hd1_32 : r0.toNat - r1.toNat < 2 ^ 32 := by omega
    let tailBs := encodeAndsAux I L (j + 1) (ands.toList.drop (j + 1))
    rw [parseAigAndsAux_step]; simp only [hlt, ↓reduceIte]
    have hrew1 : pre ++ ((encodeVarint (2 * (I + L + 1 + j) - r0.toNat) ++
        encodeVarint (r0.toNat - r1.toNat)) ++ tailBs) ++ post =
        pre ++ encodeVarint (2 * (I + L + 1 + j) - r0.toNat) ++
          (encodeVarint (r0.toNat - r1.toNat) ++ tailBs ++ post) := by simp only [List.append_assoc]
    rw [hrew1, parseVarint_encodeVarint pre
      (encodeVarint (r0.toNat - r1.toNat) ++ tailBs ++ post)
      (2 * (I + L + 1 + j) - r0.toNat) hd0_32]
    dsimp (config := { zeta := false }) only []
    have hd0_toNat : (UInt32.ofNat (2 * (I + L + 1 + j) - r0.toNat)).toNat =
        2 * (I + L + 1 + j) - r0.toNat := by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hd0_32]
    have hd0_0f : (UInt32.ofNat (2 * (I + L + 1 + j) - r0.toNat) == 0) = false := by
      apply beq_false_of_ne; intro h0
      have := congrArg UInt32.toNat h0
      rw [hd0_toNat, show (0 : UInt32).toNat = 0 from rfl] at this; omega
    rw [hd0_0f, hd0_toNat,
      show decide (2 * (I + L + 1 + j) < 2 * (I + L + 1 + j) - r0.toNat) = false from
        decide_eq_false (by omega)]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show 2 * (I + L + 1 + j) - (2 * (I + L + 1 + j) - r0.toNat) = r0.toNat by omega]
    let pre1 := pre ++ encodeVarint (2 * (I + L + 1 + j) - r0.toNat)
    have hpre1_len : pre1.length =
        pre.length + (encodeVarint (2 * (I + L + 1 + j) - r0.toNat)).length := by
      dsimp only [pre1]; simp
    have hrew2 : pre ++ encodeVarint (2 * (I + L + 1 + j) - r0.toNat) ++
        (encodeVarint (r0.toNat - r1.toNat) ++ tailBs ++ post) =
        pre1 ++ encodeVarint (r0.toNat - r1.toNat) ++ (tailBs ++ post) := by
      dsimp only [pre1]; simp only [List.append_assoc]
    rw [hrew2, ← hpre1_len, parseVarint_encodeVarint pre1 (tailBs ++ post)
      (r0.toNat - r1.toNat) hd1_32]
    dsimp (config := { zeta := false }) only []
    rw [show (UInt32.ofNat (r0.toNat - r1.toNat)).toNat = r0.toNat - r1.toNat by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hd1_32]]
    simp only [show ¬ (r0.toNat < r0.toNat - r1.toNat) by omega, ↓reduceIte,
      show r0.toNat - (r0.toNat - r1.toNat) = r1.toNat by omega, UInt32.ofNat_toNat]
    let pre2 := pre1 ++ encodeVarint (r0.toNat - r1.toNat)
    have hrew3 : pre1 ++ encodeVarint (r0.toNat - r1.toNat) ++ (tailBs ++ post) =
        pre2 ++ tailBs ++ post := by dsimp only [pre2]; simp only [List.append_assoc]
    have hlen2 : pre2.length = pre1.length + (encodeVarint (r0.toNat - r1.toNat)).length := by
      dsimp only [pre2]; simp
    rw [hrew3, ← hlen2,
      parseAigAndsAux_encodeAndsAux I L total ands hsz hwf h32 k (j + 1) pre2 post
        (acc.push (r1, r0)) (by omega),
      show acc.push (r1, r0) ++ (ands.toList.drop (j + 1)).toArray =
        acc ++ ((r1, r0) :: ands.toList.drop (j + 1)).toArray from
          Array.toList_inj.mp (by simp [Array.toList_append]),
      hlen2, hpre1_len]
    simp only [List.length_append, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem parseDec_delim (bs pre post : List UInt8)
    (c : UInt8) (hc : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) (n : Nat) (hn : n < 2 ^ 32)
    (hbs : bs = pre ++ encodeDec n ++ c :: post) :
    parseDec bs pre.length = some (UInt32.ofNat n, pre.length + (encodeDec n).length) ∧
    parseCh bs (pre.length + (encodeDec n).length) c =
      some (pre ++ encodeDec n ++ [c]).length := by
  subst hbs
  obtain ⟨hd, hch⟩ := parseDec_encodeDec pre post c hc n hn
  exact ⟨hd, by simpa [Nat.add_assoc] using hch⟩

private theorem parseAigerHdr_encodeAigerHdr (post : List UInt8)
    {M I L O A : Nat} (hM : M ≤ aigerMaxM) (hsum : M = I + L + A) (hO : O < 2 ^ 32) :
    parseAigerHdr (encodeAigerHdr M I L O A ++ post) =
      some ({ M := M, I := I, L := L, O := O, A := A }, (encodeAigerHdr M I L O A).length) := by
  have hM32 : M < 2 ^ 32 := by unfold aigerMaxM at hM; omega
  let body := encodeDec M ++ [32] ++ encodeDec I ++ [32] ++
      encodeDec L ++ [32] ++ encodeDec O ++ [32] ++ encodeDec A ++ [10] ++ post
  let full := [97, 105, 103, 32] ++ body
  have hfull : encodeAigerHdr M I L O A ++ post = full := by
    dsimp only [encodeAigerHdr, full, body]; simp only [List.append_assoc]
  unfold parseAigerHdr; simp only [bind]; rw [hfull]
  rw [show parseCh full 0 97 = some 1 from
        parseCh_at_prefix [] (105 :: 103 :: 32 :: body) 97, Option.bind_some,
      show parseCh full 1 105 = some 2 from
        parseCh_at_prefix [97] (103 :: 32 :: body) 105, Option.bind_some,
      show parseCh full 2 103 = some 3 from
        parseCh_at_prefix [97, 105] (32 :: body) 103, Option.bind_some,
      show parseCh full 3 32 = some 4 from
        parseCh_at_prefix [97, 105, 103] body 32, Option.bind_some]
  let pfx0 : List UInt8 := [97, 105, 103, 32]
  let pfx1 := pfx0 ++ encodeDec M ++ [32]
  let pfx2 := pfx1 ++ encodeDec I ++ [32]
  let pfx3 := pfx2 ++ encodeDec L ++ [32]
  let pfx4 := pfx3 ++ encodeDec O ++ [32]
  let sfx3 := encodeDec A ++ 10 :: post
  let sfx2 := encodeDec O ++ 32 :: sfx3
  let sfx1 := encodeDec L ++ 32 :: sfx2
  let sfx0 := encodeDec I ++ 32 :: sfx1
  obtain ⟨hdM, hcM⟩ := parseDec_delim full pfx0 sfx0 32 not_digit_32 M hM32
    (by simp [full, pfx0, sfx0, sfx1, sfx2, sfx3, body, List.append_assoc])
  obtain ⟨hdI, hcI⟩ := parseDec_delim full pfx1 sfx1 32 not_digit_32 I (by omega)
    (by simp [full, pfx1, pfx0, sfx1, sfx2, sfx3, body, List.append_assoc])
  obtain ⟨hdL, hcL⟩ := parseDec_delim full pfx2 sfx2 32 not_digit_32 L (by omega)
    (by simp [full, pfx2, pfx1, pfx0, sfx2, sfx3, body, List.append_assoc])
  obtain ⟨hdO, hcO⟩ := parseDec_delim full pfx3 sfx3 32 not_digit_32 O hO
    (by simp [full, pfx3, pfx2, pfx1, pfx0, sfx3, body, List.append_assoc])
  obtain ⟨hdA, hcA⟩ := parseDec_delim full pfx4 post 10 not_digit_10 A (by omega)
    (by simp [full, pfx4, pfx3, pfx2, pfx1, pfx0, body, List.append_assoc])
  rw [show (4 : Nat) = pfx0.length from rfl, hdM, Option.bind_some]; dsimp only
  rw [hcM, Option.bind_some, hdI, Option.bind_some]; dsimp only
  rw [hcI, Option.bind_some, hdL, Option.bind_some]; dsimp only
  rw [hcL, Option.bind_some, hdO, Option.bind_some]; dsimp only
  rw [hcO, Option.bind_some, hdA, Option.bind_some]; dsimp only
  rw [hcA, Option.bind_some]
  simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hM32,
    Nat.mod_eq_of_lt (show I < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show L < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt hO, Nat.mod_eq_of_lt (show A < 2 ^ 32 by omega),
    decide_eq_true hM, beq_iff_eq.mpr hsum, Bool.and_self, ↓reduceIte]
  rfl

public section

/-- Exact round-trip for `encodeAigerSeq` on every well-formed `AigerSeq` (`g.O < 2^32`). -/
theorem parseAigerSeq_encodeAigerSeq {g : AigerSeq} (hwf : g.Wf) (hO : g.O < 2 ^ 32) :
    parseAigerSeq (encodeAigerSeq g) = some g := by
  have hM_le : g.M ≤ aigerMaxM := hwf.m_le
  have hM32 : 2 * g.M + 1 < 2 ^ 32 := by unfold aigerMaxM at hM_le; omega
  unfold parseAigerSeq encodeAigerSeq
  simp only [bind, Option.bind]
  let hdrBs := encodeAigerHdr g.M g.I g.L g.O g.A
  let latBs := encodeLatchesGo g.I g.latchNext g.latchReset g.L 0
  let outBs := encodeLitLines g.outs.toList
  let andBs := encodeAndsAux g.I g.L 0 g.ands.toList
  have hrew0 : hdrBs ++ latBs ++ outBs ++ andBs =
      hdrBs ++ (latBs ++ outBs ++ andBs) := by simp only [List.append_assoc]
  rw [hrew0, parseAigerHdr_encodeAigerHdr _ hM_le rfl hO]
  dsimp (config := { zeta := false }) only []
  have hrew1 : hdrBs ++ (latBs ++ outBs ++ andBs) = hdrBs ++ latBs ++ (outBs ++ andBs) := by
    simp only [List.append_assoc]
  rw [hrew1, parseLatchesAux_encodeLatchesGo g.I g.M g.L g.latchNext g.latchReset
      hwf.latchNext_sz hwf.latchReset_sz hwf.latchNext_bd (by dsimp only [AigerSeq.M]; omega)
      hM32 g.L 0 hdrBs (outBs ++ andBs) #[] #[] (Nat.zero_add g.L)]
  dsimp (config := { zeta := false }) only []
  let pre2 := hdrBs ++ latBs
  have hlen2 : pre2.length = hdrBs.length + latBs.length := by dsimp only [pre2]; simp
  have hout_len : g.outs.toList.length = g.O := by simp [hwf.outs_sz]
  have hout_bd : ∀ l ∈ g.outs.toList, l.toNat ≤ 2 * g.M + 1 := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hl)
    exact hwf.outs_bd j hj
  have hrew2 : hdrBs ++ latBs ++ (outBs ++ andBs) = pre2 ++ outBs ++ andBs := by
    dsimp only [pre2]; simp only [List.append_assoc]
  have hout_step := hout_len ▸
    parseAigOutsAux_encodeLitLines g.M g.outs.toList pre2 andBs #[] hout_bd hM32
  rw [hrew2, ← hlen2, hout_step]
  dsimp (config := { zeta := false }) only []
  let pre3 := pre2 ++ outBs
  have hlen3 : pre3.length = pre2.length + outBs.length := by dsimp only [pre3]; simp
  have hrew3 : pre2 ++ outBs ++ andBs = pre3 ++ encodeAndsAux g.I g.L 0 (g.ands.toList.drop 0) ++
      [] := by dsimp only [pre3, andBs]; simp only [List.drop_zero, List.append_nil]
  rw [hrew3, ← hlen3,
    parseAigAndsAux_encodeAndsAux g.I g.L g.A g.ands hwf.ands_sz hwf.ands_wf
      (by dsimp only [AigerSeq.M] at hM32; omega) g.A 0 pre3 [] #[] (Nat.zero_add g.A)]
  dsimp (config := { zeta := false }) only []
  cases g
  simp only [List.drop_zero, Array.empty_append, Array.toArray_toList]

/-- Five-field AIGER 1.9 round-trip corollary on `encodeAigerSeq g`. -/
theorem parseAiger19_encodeAigerSeq {g : AigerSeq} (hwf : g.Wf) (hO : g.O < 2 ^ 32) :
    parseAiger19 (encodeAigerSeq g) = some (Aiger19.ofSeq g) :=
  parseAiger19_of_parseAigerSeq (parseAigerSeq_encodeAigerSeq hwf hO)

end

end LeanQbe.T.Examples.CircuitLib.Aiger19
