/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Spec
public import LeanQbe.T.Examples.Cec.ElabAigNative.Emit
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Untrusted Linear-Time `VSP1` v1 Verilog-Span Witness Emitter
(`LeanQbe.T.Examples.Cec.VerilogSpanNative.Emit`)

Generates `VSP1` v1 binary witness payloads (`ByteArray`) from raw structural Verilog source bytes
and an `ElabAigWire` witness:
- `scanVerilogSpans`: linear `O(N)` byte-span scanner partitioning raw structural Verilog bytes into
  `MODULE_HDR` (`0`), `DECL` (`1`), `ASSIGN` (`2`), `CELL_INST` (`3`), and `ENDMODULE` (`4`) spans
  modulo whitespace (` `, `\t`, `\n`, `\r`), `//...\n` line comments, and `/*...*/` block comments.
- `findSpanIdent`: extracts `(off, len)` of a module/cell identifier inside a Verilog byte span.
- `emitVerilogSpanWitnessBA`: packages scanned spans + hierarchy/port/cell/clock-hop/dead-net
  tables into `(VerilogSpanWire, ByteArray)` ready for `verilogSpanCheckProc`.

Note: `Emit.lean` is completely untrusted — every emitted payload is verified by the proved native
x86-64 checker `verilogSpanCheckProc` (`NativeVerilogSpan.verilogSpanReal`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.VerilogSpanNative

open LeanQbe.T.Examples.Cec.ElabAigNative

@[expose] public section

/-- True iff byte `b` is an ASCII identifier character (`[A-Za-z0-9_$]`). -/
def isVspIdentChar (b : UInt8) : Bool :=
  let c := b.toNat
  (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) || c == 95 || c == 36

/-- True iff byte `b` is Verilog whitespace (` `, `\t`, `\n`, `\r`). -/
def isVspWsByte (b : UInt8) : Bool :=
  isVspWs b.toNat

/-- Skip whitespace, `//...\n`, and `/*...*/` comments in a `ByteArray` starting at `pos`.
Returns `none` on an unterminated `/*` block comment. -/
def skipWsCmtsBA (ba : ByteArray) (pos : Nat) : Option Nat :=
  let n := ba.size
  let rec loop (p : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => some p
    | fuel' + 1 =>
      if hLt : p < n then
        let c := (ba.get p hLt).toNat
        if isVspWs c then
          loop (p + 1) fuel'
        else if c == 47 then
          if h1 : p + 1 < n then
            let c1 := (ba.get (p + 1) h1).toNat
            if c1 == 47 then
              let rec skipLine (q : Nat) (f : Nat) : Nat :=
                match f with
                | 0 => n
                | f' + 1 =>
                  if hq : q < n then
                    if (ba.get q hq).toNat == 10 then q + 1 else skipLine (q + 1) f'
                  else n
              loop (skipLine (p + 2) (n - p)) fuel'
            else if c1 == 42 then
              let rec skipBlk (q : Nat) (f : Nat) : Option Nat :=
                match f with
                | 0 => none
                | f' + 1 =>
                  if hq1 : q + 1 < n then
                    have hq : q < n := by omega
                    if (ba.get q hq).toNat == 42 && (ba.get (q + 1) hq1).toNat == 47 then
                      some (q + 2)
                    else skipBlk (q + 1) f'
                  else none
              match skipBlk (p + 2) (n - p) with
              | some nxt => loop nxt fuel'
              | none => none
            else some p
          else some p
        else some p
      else some p
  loop pos (n - pos + 1)

/-- Check if `ba` at `pos` starts with ASCII keyword `kw` followed by a non-identifier boundary. -/
def matchKeywordAt (ba : ByteArray) (pos : Nat) (kw : String) : Bool :=
  let kbs := kw.toUTF8
  let klen := kbs.size
  if pos + klen > ba.size then false
  else
    let rec chk (i : Nat) : Bool :=
      if h : i < kbs.size then
        let b1 := ba.get! (pos + i)
        let b2 := kbs.get i h
        if b1 == b2 then chk (i + 1) else false
      else true
    termination_by kbs.size - i
    if !chk 0 then false
    else if pos + klen == ba.size then true
    else !isVspIdentChar (ba.get! (pos + klen))

/-- Scan forward from `pos` to the byte immediately after the next `;` (skipping comments). -/
def scanPastSemiBA (ba : ByteArray) (pos : Nat) : Option Nat :=
  let n := ba.size
  let rec loop (p : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if hLt : p < n then
        let c := (ba.get p hLt).toNat
        if c == 59 then some (p + 1)
        else if c == 47 then
          if h1 : p + 1 < n then
            let c1 := (ba.get (p + 1) h1).toNat
            if c1 == 47 then
              let rec skipLine (q : Nat) (f : Nat) : Nat :=
                match f with
                | 0 => n
                | f' + 1 =>
                  if hq : q < n then
                    if (ba.get q hq).toNat == 10 then q + 1 else skipLine (q + 1) f'
                  else n
              loop (skipLine (p + 2) (n - p)) fuel'
            else if c1 == 42 then
              let rec skipBlk (q : Nat) (f : Nat) : Option Nat :=
                match f with
                | 0 => none
                | f' + 1 =>
                  if hq1 : q + 1 < n then
                    have hq : q < n := by omega
                    if (ba.get q hq).toNat == 42 && (ba.get (q + 1) hq1).toNat == 47 then
                      some (q + 2)
                    else skipBlk (q + 1) f'
                  else none
              match skipBlk (p + 2) (n - p) with
              | some nxt => loop nxt fuel'
              | none => none
            else loop (p + 1) fuel'
          else loop (p + 1) fuel'
        else loop (p + 1) fuel'
      else none
  loop pos (n - pos + 1)

/-- Linear-time `O(|ba|)` Verilog statement byte-span scanner matching `Spec.checkVspPass1`. -/
def scanVerilogSpansBA (ba : ByteArray) : Except String (Array VspSpan) :=
  let n := ba.size
  let rec loop (pos : Nat) (acc : Array VspSpan) (fuel : Nat) : Except String (Array VspSpan) :=
    match fuel with
    | 0 => .error "scanVerilogSpansBA: fuel exhausted"
    | fuel' + 1 =>
      match skipWsCmtsBA ba pos with
      | none => .error s!"scanVerilogSpansBA: unterminated block comment near byte {pos}"
      | some p1 =>
        if p1 >= n then .ok acc
        else if matchKeywordAt ba p1 "endmodule" then
          let endP := p1 + 9
          loop endP (acc.push { startByte := p1, endByte := endP, kind := 4 }) fuel'
        else
          let kind : Nat :=
            if matchKeywordAt ba p1 "module" then 0
            else if matchKeywordAt ba p1 "assign" then 2
            else if matchKeywordAt ba p1 "wire" || matchKeywordAt ba p1 "input" ||
                    matchKeywordAt ba p1 "output" || matchKeywordAt ba p1 "inout" ||
                    matchKeywordAt ba p1 "reg" || matchKeywordAt ba p1 "tri" ||
                    matchKeywordAt ba p1 "supply0" || matchKeywordAt ba p1 "supply1" ||
                    matchKeywordAt ba p1 "parameter" || matchKeywordAt ba p1 "localparam" then 1
            else 3
          match scanPastSemiBA ba p1 with
          | none => .error s!"scanVerilogSpansBA: missing ';' for statement at byte {p1}"
          | some endP =>
            if endP ≤ p1 || endP > n then
              .error s!"scanVerilogSpansBA: invalid span [{p1}, {endP})"
            else
              loop endP (acc.push { startByte := p1, endByte := endP, kind := kind }) fuel'
  loop 0 #[] (n + 1)

/-- Convenience wrapper over `List UInt8`. -/
def scanVerilogSpans (nlBs : List UInt8) : Except String (Array VspSpan) :=
  scanVerilogSpansBA (ByteArray.mk nlBs.toArray)

/-- Extract `(off, len)` of the module/cell name identifier inside a `MODULE_HDR` (`kind=0`) or
`CELL_INST` (`kind=3`) span. -/
def findSpanIdentBA (ba : ByteArray) (sp : VspSpan) : Option (Nat × Nat) :=
  let startP :=
    if sp.kind == 0 && matchKeywordAt ba sp.startByte "module" then
      (skipWsCmtsBA ba (sp.startByte + 6)).getD (sp.startByte + 6)
    else sp.startByte
  if startP ≥ sp.endByte then none
  else
    let rec scanId (q : Nat) : Nat :=
      if h : q < sp.endByte then
        if isVspIdentChar (ba.get! q) then scanId (q + 1) else q
      else q
    termination_by sp.endByte - q
    let endId := scanId startP
    if endId > startP then some (startP, endId - startP) else none

/-- Emit a `VSP1` v1 `(VerilogSpanWire, ByteArray)` witness from raw Verilog source `nlBA`,
an `ElabAigWire` `elag`, and precomputed hierarchy/port/cell/clock-hop/dead-net tables. -/
def emitVerilogSpanWitnessBA
    (nlBA : ByteArray) (elag : ElabAigWire)
    (insts : Array VspInst) (ports : Array VspPortBind)
    (cells : Array VspCellRec) (clkHops : Array VspClkHop)
    (deadFlags : Array Nat := #[]) : Except String (VerilogSpanWire × ByteArray) := do
  let spans ← scanVerilogSpansBA nlBA
  let mut deadNorm : Array Nat := Array.mkEmpty elag.numNets
  for id in [0:elag.numNets] do
    deadNorm := deadNorm.push (deadFlags.getD id 0)
  let v : VerilogSpanWire :=
    { nSpans      := spans.size
    , nInsts      := insts.size
    , nPorts      := ports.size
    , nCells      := cells.size
    , nClkHops    := clkHops.size
    , nDeadNets   := elag.numNets
    , elagNumNets := elag.numNets
    , elagNOp     := elag.nOp
    , spans       := spans
    , insts       := insts
    , ports       := ports
    , cells       := cells
    , clkHops     := clkHops
    , deadFlags   := deadNorm }
  return (v, fastEncodeVerilogSpanWireBA v)

end

#assert_std3 scanVerilogSpansBA
#assert_std3 findSpanIdentBA
#assert_std3 emitVerilogSpanWitnessBA

end LeanQbe.T.Examples.Cec.VerilogSpanNative
