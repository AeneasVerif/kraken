/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.AArch64.Syntax

/-!
# AArch64 Post-ISel Adjacent `STR`/`LDR` → `STP`/`LDP` Pairing (`IselPair`)

Pure syntax peephole over `List Directive` (`Kraken.Directive Instr ConstExpr`) combining:
1. Adjacent `2 -> 1` unindexed base+offset `STR`/`LDR` instructions (`.W64` `X` and `.W32` `W`,
   with `Xn` or `SP` bases) into `.STP`/`.LDP`.
2. Three-instruction `3 -> 2` peepholes (`pairStep3?`):
   - Indexed `STR`/`LDR t1, [rb, ri, lsl/uxtw #k]; ADD X16, rb, ri, lsl/uxtw #k;
     STR/LDR t2, [X16, #±sc]` into `[ADD X16, rb, ri, lsl/uxtw #k, STP/LDP t1, t2, [X16, #loOff]]`.
   - Adjacent `STR` pair separated by a non-conflicting 1-instruction constant materialization
     (`MOVZ`/`MOVN`/`ORR_i` into `.W64` `Xd`), hoisted ahead of the fused `STP`.
   - Adjacent `LDR` pair separated by 1 non-conflicting unindexed `LDR`, or adjacent `STR` pair
     separated by 1 disjoint same-base unindexed `STR`, hoisted ahead of the fused `LDP`/`STP`.
   - `ADD rd, rb, #imm; STR/LDR t1, [rd]; STR/LDR t2, [rb, #o3]` (`rd ≠ rb`) into
     `[ADD rd, rb, #imm, STP/LDP t1, t2, [rb, #lo]]`, rebasing the first access to `[rb, #imm]`.

Constraints enforced symmetrically with `Arm64.Asm.Encode.resolvePairOffset` and AArch64 hardware
semantics:
- Unindexed immediate address offset
  `{ base := b, off := .imm { imm := .int64 off, index := none } }`.
- Offset alignment and signed 7-bit scaled range:
  - `.W64`: scale `8`, offset in `[-512, 504]`, `off % 8 = 0`.
  - `.W32`: scale `4`, offset in `[-256, 252]`, `off % 4 = 0`.
- Reordered pairs (`[base, #lo + sc]` followed by `[base, #lo]`) are combined into `STP`/`LDP`
  at `#lo` with swapped transfer registers.
- `LDP` destination hazard guards: distinct destination registers (`dst1 ≠ dst2`, rejecting
  UNPREDICTABLE `ldp x, x` / `ldp xzr, xzr`) and first load does not overwrite the base register
  (`dst1 ≠ base`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

/-- Byte scale of a register-width memory access (`4` for `.W32`, `8` for `.W64`). -/
def regWidthScale : RegWidth → Int
  | .W32 => 4
  | .W64 => 8

/-- Signed 7-bit scaled-offset check matching `Arm64.Asm.Encode.resolvePairOffset`. -/
def pairOffsetOk (w : RegWidth) (off : Int) : Bool :=
  let sc := regWidthScale w
  decide (off % sc = 0) && decide (-64 * sc ≤ off) && decide (off ≤ 63 * sc)

/-- Extract `(base, off)` when `a` is an unindexed `Int64`-offset immediate memory operand. -/
def unindexedImm? (a : AddrExpr) : Option (RegOrSp .W64 × Int64) :=
  match a.off with
  | .imm { imm := .int64 off, index := none } => some (a.base, off)
  | _ => none

/-- Construct an unindexed `Int64`-offset immediate memory operand `[base, #off]`. -/
def mkUnindexedImm (base : RegOrSp .W64) (off : Int64) : AddrExpr :=
  { base := base, off := .imm { imm := .int64 off, index := none } }

/-- Check if two offsets at width `w` are adjacent and fit `STP`/`LDP`, returning `(lo, inOrder)`.
When `inOrder = true`, `off2 = off1 + sc`; when `false`, `off1 = off2 + sc`. -/
def pairOffsets? (w : RegWidth) (off1 off2 : Int64) : Option (Int64 × Bool) :=
  let sc := regWidthScale w
  let o1 := off1.toInt
  let o2 := off2.toInt
  if o2 = o1 + sc ∧ pairOffsetOk w o1 = true then
    some (off1, true)
  else if o1 = o2 + sc ∧ pairOffsetOk w o2 = true then
    some (off2, false)
  else
    none

/-- Return `true` when writing `dst` clobbers the 64-bit base register `base`. -/
def regOrZrConflictsBase {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) : Bool :=
  match dst, base with
  | .low (.reg x) _, .low (.reg y) _ => decide (x = y)
  | _, _ => false

/-- Return `true` when two `RegOrZr` operands (possibly different widths) write the same GP reg. -/
def regOrZrConflictsReg {w1 w2 : RegWidth} (r1 : RegOrZr w1) (r2 : RegOrZr w2) : Bool :=
  match r1, r2 with
  | .low (.reg x) _, .low (.reg y) _ => decide (x = y)
  | _, _ => false

/-- Return `true` when two same-width `RegOrZr` operands name the same register (or both `XZR`). -/
def sameRegOrZr {w : RegWidth} (r1 r2 : RegOrZr w) : Bool :=
  decide (r1 = r2)

/-- Return `true` when `[o1, o1 + s1)` and `[o2, o2 + s2)` are disjoint mod `2^64`. -/
def offDisjointBytes (o1 : Int64) (s1 : Nat) (o2 : Int64) (s2 : Nat) : Bool :=
  let diff := (o2.toBitVec - o1.toBitVec).toNat
  decide (s1 ≤ diff ∧ diff + s2 ≤ 2 ^ 64)

/-- Return `true` when `[o1, o1 + bytes w1)` and `[o2, o2 + bytes w2)` are disjoint mod `2^64`. -/
def offDisjoint (o1 : Int64) (w1 : RegWidth) (o2 : Int64) (w2 : RegWidth) : Bool :=
  offDisjointBytes o1 (regWidthScale w1).toNat o2 (regWidthScale w2).toNat

/-- Normalized view of a pairable base+offset `STR` or `LDR` directive. -/
inductive PairCand where
  | store (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (off : Int64)
  | load (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (off : Int64)

/-- Reconstruct the original `Directive` represented by a `PairCand`. -/
def PairCand.toDir : PairCand → Directive
  | .store w src base off => .instr ⟨w, .STR src (mkUnindexedImm base off)⟩
  | .load w dst base off => .instr ⟨w, .LDR dst (.addr (mkUnindexedImm base off))⟩

/-- Extract a `PairCand` when `d` is an unindexed base+`Int64`-offset `STR` or `LDR`. -/
def pairCand? : Directive → Option PairCand
  | .instr ⟨w, .STR s a⟩ =>
    match unindexedImm? a with
    | some (b, o) => some (.store w s b o)
    | none => none
  | .instr ⟨w, .LDR r (.addr a)⟩ =>
    match unindexedImm? a with
    | some (b, o) => some (.load w r b o)
    | none => none
  | _ => none

/-- Try to fuse two adjacent `STR` candidates into one `STP` directive. -/
def pairStoreAux? (w : RegWidth) (s1 : RegOrZr w) (b1 : RegOrSp .W64) (o1 : Int64)
    (s2 : RegOrZr w) (b2 : RegOrSp .W64) (o2 : Int64) : Option Directive :=
  if b1 = b2 then
    match pairOffsets? w o1 o2 with
    | some (loOff, inOrder) =>
      let t1 := if inOrder then s1 else s2
      let t2 := if inOrder then s2 else s1
      some (.instr ⟨w, .STP t1 t2 (mkUnindexedImm b1 loOff)⟩)
    | none => none
  else
    none

/-- Try to fuse two adjacent `LDR` candidates into one `LDP` directive, with AArch64 hazards. -/
def pairLoadAux? (w : RegWidth) (r1 : RegOrZr w) (b1 : RegOrSp .W64) (o1 : Int64)
    (r2 : RegOrZr w) (b2 : RegOrSp .W64) (o2 : Int64) : Option Directive :=
  if b1 = b2 ∧ sameRegOrZr r1 r2 = false ∧ regOrZrConflictsBase r1 b1 = false then
    match pairOffsets? w o1 o2 with
    | some (loOff, inOrder) =>
      let t1 := if inOrder then r1 else r2
      let t2 := if inOrder then r2 else r1
      some (.instr ⟨w, .LDP t1 t2 (mkUnindexedImm b1 loOff)⟩)
    | none => none
  else
    none

/-- Exact flag-free 32-bit self-move `ORR wd, wzr, wd` (`mov wd, wd`). -/
def mkSelfMov32 (d : XReg) : Directive :=
  .instr ⟨.W32, .ORR_s (.low (.reg d) .W32) (.low .XZR .W32)
    { reg := .low (.reg d) .W32, amount := 0, shift := .LSL }⟩

/-- Narrow a 64-bit `RegOrZr` operand to its 32-bit `W` view (`XZR -> WZR`, `Xr -> Wr`). -/
def regOrZr32 : RegOrZr .W64 → RegOrZr .W32
  | .low r _ => .low r .W32

/-- True iff `dir` is `ORR wd, wzr, wd` (`mov wd, wd`) for `d`. -/
def isSelfMov32Reg (d : XReg) : Directive → Bool
  | .instr ⟨.W32, .ORR_s (.low (.reg d1) .W32) (.low .XZR .W32)
      { reg := .low (.reg d2) .W32, amount := amt, shift := .LSL }⟩ =>
    decide (d1 = d ∧ d2 = d ∧ amt = 0)
  | _ => false

/-- True iff `dir` is `ORR wd, wzr, wd` for some `d : XReg`. -/
def isSelfMov32 : Directive → Bool
  | .instr ⟨.W32, .ORR_s (.low (.reg d1) .W32) (.low .XZR .W32)
      { reg := .low (.reg d2) .W32, amount := amt, shift := .LSL }⟩ =>
    decide (d1 = d2 ∧ amt = 0)
  | _ => false

/-- Construct `UBFM xd, xd, #0, #imms` (`ubfx xd, xd, #0, #(imms+1)`). -/
def mkSelfUbfm64 (d : XReg) (imms : Nat) : Directive :=
  .instr ⟨.W64, .UBFM (.low (.reg d) .W64) (.low (.reg d) .W64) 0 imms⟩

/-- Extract `imms` (`imms ≤ 63`) when `dir` is `UBFM xd, xd, #0, #imms` for `d`. -/
def selfUbfm64Imms? (d : XReg) : Directive → Option Nat
  | .instr ⟨.W64, .UBFM (.low (.reg d1) .W64) (.low (.reg d2) .W64) 0 imms⟩ =>
    if d1 = d ∧ d2 = d ∧ imms ≤ 63 then some imms else none
  | _ => none

/-- True iff `dir` is `UBFM xd, xd, #0, #imms` (`imms ≤ 63`) for some `d : XReg`. -/
def isSelfUbfm64 : Directive → Bool
  | .instr ⟨.W64, .UBFM (.low (.reg d1) .W64) (.low (.reg d2) .W64) 0 imms⟩ =>
    decide (d1 = d2 ∧ imms ≤ 63)
  | _ => false

/-- Check that an `AddrExpr` uses a pure unindexed immediate or register offset. -/
def isPureUnindexedAddr (a : AddrExpr) : Bool :=
  match a.off with
  | .imm { imm := .int64 _, index := none } => true
  | .reg _ => true
  | _ => false

/-- Elide or narrow trailing `ORR wd, wzr, wd` (`mov wd, wd`) and redundant `UBFM xd, xd, #0, #imms`
(`ubfx xd, xd, #0, #(imms+1)`) pairs (`2 -> 1`, 100% `Arm64.AsmV2`-encodable). -/
def selfOrrStep? (d1 d2 : Directive) : Option Directive :=
  match d1 with
  | .instr ⟨.W64, .AND_i (.low (.reg d) .W64) _ (.int64 imm)⟩ =>
    if 0 ≤ imm.toInt ∧ imm.toInt < 2 ^ 32 ∧ isSelfMov32Reg d d2 = true then some d1 else none
  | .instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr imms⟩ =>
    if immr ≤ imms ∧ imms ≤ 63 ∧ imms < immr + 32 ∧ isSelfMov32Reg d d2 = true then some d1
    else if 33 ≤ immr ∧ immr ≤ 63 ∧ imms + 1 = immr ∧ isSelfMov32Reg d d2 = true then
      some (.instr ⟨.W32, .UBFM (.low (.reg d) .W32) (regOrZr32 rn) (immr - 32) (imms - 32)⟩)
    else none
  | .instr ⟨.W64, .CSINC (.low (.reg d) .W64) rn rm cc⟩ =>
    if isSelfMov32Reg d d2 = true then
      some (.instr ⟨.W32, .CSINC (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
    else if rn = .low .XZR .W64 ∧ rm = .low .XZR .W64 ∧ (selfUbfm64Imms? d d2).isSome then
      some d1
    else none
  | .instr ⟨.W64, .CSEL (.low (.reg d) .W64) rn rm cc⟩ =>
    if isSelfMov32Reg d d2 = true then
      some (.instr ⟨.W32, .CSEL (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
    else none
  | .instr ⟨.W64, .CSINV (.low (.reg d) .W64) rn rm cc⟩ =>
    if isSelfMov32Reg d d2 = true then
      some (.instr ⟨.W32, .CSINV (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
    else none
  | .instr ⟨.W64, .CSNEG (.low (.reg d) .W64) rn rm cc⟩ =>
    if isSelfMov32Reg d d2 = true then
      some (.instr ⟨.W32, .CSNEG (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
    else none
  | .instr ⟨.W64, .ORR_s (.low (.reg d) .W64) (.low .XZR .W64)
      { reg := rn, amount := amt, shift := .LSL }⟩ =>
    if amt = 0 then
      if isSelfMov32Reg d d2 = true then
        some (.instr ⟨.W32, .ORR_s (.low (.reg d) .W32) (.low .XZR .W32)
          { reg := regOrZr32 rn, amount := 0, shift := .LSL }⟩)
      else match selfUbfm64Imms? d d2 with
        | some imms => some (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn 0 imms⟩)
        | none => none
    else none
  | .instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩ =>
    if 0 ≤ imm.toInt ∧ imm.toInt < 65536 then
      if isSelfMov32Reg d d2 = true then some d1
      else match selfUbfm64Imms? d d2 with
        | some imms => if imm.toInt < 2 ^ (imms + 1) then some d1 else none
        | none => none
    else none
  | .instr ⟨.W32, .LDRB (.low (.reg d) .W32) a⟩ =>
    if isPureUnindexedAddr a = true then
      match selfUbfm64Imms? d d2 with
      | some imms => if 7 ≤ imms then some d1 else none
      | none => none
    else none
  | .instr ⟨.W32, .LDRH (.low (.reg d) .W32) a⟩ =>
    if isPureUnindexedAddr a = true then
      match selfUbfm64Imms? d d2 with
      | some imms => if 15 ≤ imms then some d1 else none
      | none => none
    else none
  | _ => none

/-- Single-step adjacency matcher combining two `STR`s into `STP`, two `LDR`s into `LDP`, or
eliding a redundant 32-bit self-`ORR` after a upper-32-zeroing 64-bit `AND_i`/`UBFM`. -/
def pairStep? (d1 d2 : Directive) : Option Directive :=
  match pairCand? d1, pairCand? d2 with
  | some (.store .W64 s1 b1 o1), some (.store .W64 s2 b2 o2) =>
      pairStoreAux? .W64 s1 b1 o1 s2 b2 o2
  | some (.store .W32 s1 b1 o1), some (.store .W32 s2 b2 o2) =>
      pairStoreAux? .W32 s1 b1 o1 s2 b2 o2
  | some (.load .W64 r1 b1 o1), some (.load .W64 r2 b2 o2) =>
      pairLoadAux? .W64 r1 b1 o1 r2 b2 o2
  | some (.load .W32 r1 b1 o1), some (.load .W32 r2 b2 o2) =>
      pairLoadAux? .W32 r1 b1 o1 r2 b2 o2
  | _, _ => selfOrrStep? d1 d2

/-- Convert a memory-extend shift amount (`E0..E3`) to the matching arithmetic `ExtendAmount`. -/
def memExtToExt : MemExtendAmount → ExtendAmount
  | .E0 => .E0 | .E1 => .E1 | .E2 => .E2 | .E3 => .E3

/-- Convert a memory-extend shift amount (`E0..E3`) to its `Int64` shift count (`0..3`). -/
def memExtToInt64 : MemExtendAmount → Int64
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3

/-- Construct an indexed memory operand `[rb, ri, lsl #amt]` (`zext = false`) or
`[rb, w_ri, uxtw #amt]` (`zext = true`). -/
def mkIndexedAddr (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) : AddrExpr :=
  { base := .low (.reg rb) .W64
    off := .reg
      { reg := if zext then ⟨.W32, .low (.reg ri) .W32⟩ else ⟨.W64, .low (.reg ri) .W64⟩
        ext := { type := if zext then .UXTW else .UXTX, amount := amt } } }

/-- Extract `(rb, ri, zext, amt)` from an indexed register-offset `AddrExpr`. -/
def indexedAddr? (a : AddrExpr) : Option (XReg × XReg × Bool × MemExtendAmount) :=
  match a with
  | { base := .low (.reg rb) .W64
      off := .reg { reg := ⟨.W64, .low (.reg ri) .W64⟩
                    ext := { type := .UXTX, amount := amt } } } =>
    some (rb, ri, false, amt)
  | { base := .low (.reg rb) .W64
      off := .reg { reg := ⟨.W32, .low (.reg ri) .W32⟩
                    ext := { type := .UXTW, amount := amt } } } =>
    some (rb, ri, true, amt)
  | _ => none

/-- Exact flag-free `ADD X16, rb, ri, lsl/uxtw #amt` directive matching `armAddIdxShiftI`. -/
def mkAddIdxX16 (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) : Directive :=
  if zext then
    .instr ⟨.W64, .ADD_e (.low (.reg .X16) .W64) (.low (.reg rb) .W64)
      (.ext { reg := ⟨.W32, .low (.reg ri) .W32⟩
              ext := { type := .UXTW, amount := memExtToExt amt } })⟩
  else
    .instr ⟨.W64, .ADD_s (.low (.reg .X16) .W64) (.low (.reg rb) .W64)
      { reg := .low (.reg ri) .W64, amount := memExtToInt64 amt, shift := .LSL }⟩

/-- Extract destination `XReg` when `d` is a pure 1-insn 64-bit immediate materialization
(`MOVZ`, `MOVN`, or `ORR_i` from `XZR` with an `.int64` immediate). -/
def movImmDst? : Directive → Option XReg
  | .instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 _) _⟩ => some d
  | .instr ⟨.W64, .MOVN (.low (.reg d) .W64) (.int64 _) _⟩ => some d
  | .instr ⟨.W64, .ORR_i (.low (.reg d) .W64) (.low .XZR .W64) (.int64 _)⟩ => some d
  | _ => none

/-- Indexed `3 -> 2` matcher helper for `STR`/`LDR [rb, ri, ext]; ADD X16; STR/LDR [X16, #±sc]`. -/
def pairStep3IdxAux? (isStore : Bool) (w : RegWidth) (t1 : RegOrZr w) (a1 : AddrExpr)
    (d2 d3 : Directive) : Option (Directive × Directive) :=
  match indexedAddr? a1, pairCand? d3 with
  | some (rb, ri, zext, amt), some c3 =>
    let b16 : RegOrSp .W64 := .low (.reg .X16) .W64
    if d2 = mkAddIdxX16 rb ri zext amt ∧ rb ≠ .X16 ∧ ri ≠ .X16 ∧
       regOrZrConflictsBase t1 b16 = false then
      match isStore, w, c3 with
      | true, .W32, .store .W32 t2 b3 o3 =>
        if b3 = b16 then (pairStoreAux? .W32 t1 b16 0 t2 b16 o3).map (d2, ·) else none
      | true, .W64, .store .W64 t2 b3 o3 =>
        if b3 = b16 then (pairStoreAux? .W64 t1 b16 0 t2 b16 o3).map (d2, ·) else none
      | false, .W32, .load .W32 t2 b3 o3 =>
        if b3 = b16 ∧ regOrZrConflictsBase t1 (.low (.reg rb) .W64) = false ∧
           regOrZrConflictsBase t1 (.low (.reg ri) .W64) = false then
          (pairLoadAux? .W32 t1 b16 0 t2 b16 o3).map (d2, ·)
        else none
      | false, .W64, .load .W64 t2 b3 o3 =>
        if b3 = b16 ∧ regOrZrConflictsBase t1 (.low (.reg rb) .W64) = false ∧
           regOrZrConflictsBase t1 (.low (.reg ri) .W64) = false then
          (pairLoadAux? .W64 t1 b16 0 t2 b16 o3).map (d2, ·)
        else none
      | _, _, _ => none
    else none
  | _, _ => none

/-- Match indexed `STR/LDR [rb, ri, ext]; ADD X16, rb, ri, ext; STR/LDR [X16, #±sc]`. -/
def pairStep3Idx? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  match d1 with
  | .instr ⟨w, .STR t1 a1⟩ => pairStep3IdxAux? true w t1 a1 d2 d3
  | .instr ⟨w, .LDR t1 (.addr a1)⟩ => pairStep3IdxAux? false w t1 a1 d2 d3
  | _ => none

/-- Match `STR [b, #o1]; MOVZ/MOVN/ORR_i d, #c; STR [b, #o2]` -> `[d2, STP [b, #lo]]`. -/
def pairStep3Mov? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  match pairCand? d1, movImmDst? d2, pairCand? d3 with
  | some (.store .W32 s1 b1 o1), some d, some (.store .W32 s2 b2 o2) =>
    if b1 ≠ .low (.reg d) .W64 ∧ regOrZrConflictsBase s1 (.low (.reg d) .W64) = false then
      (pairStoreAux? .W32 s1 b1 o1 s2 b2 o2).map (d2, ·)
    else none
  | some (.store .W64 s1 b1 o1), some d, some (.store .W64 s2 b2 o2) =>
    if b1 ≠ .low (.reg d) .W64 ∧ regOrZrConflictsBase s1 (.low (.reg d) .W64) = false then
      (pairStoreAux? .W64 s1 b1 o1 s2 b2 o2).map (d2, ·)
    else none
  | _, _, _ => none

/-- Match non-contiguous `LDR; LDR; LDR` -> `[d2, LDP]` or disjoint same-base
`STR; STR; STR` -> `[d2, STP]`. -/
def pairStep3Mem? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  match pairCand? d1, pairCand? d2, pairCand? d3 with
  | some (.load .W32 r1 b1 o1), some (.load _ r2 b2 _), some (.load .W32 r3 b3 o3) =>
    if regOrZrConflictsBase r1 b2 = false ∧ regOrZrConflictsBase r2 b1 = false ∧
       regOrZrConflictsReg r1 r2 = false then
      (pairLoadAux? .W32 r1 b1 o1 r3 b3 o3).map (d2, ·)
    else none
  | some (.load .W64 r1 b1 o1), some (.load _ r2 b2 _), some (.load .W64 r3 b3 o3) =>
    if regOrZrConflictsBase r1 b2 = false ∧ regOrZrConflictsBase r2 b1 = false ∧
       regOrZrConflictsReg r1 r2 = false then
      (pairLoadAux? .W64 r1 b1 o1 r3 b3 o3).map (d2, ·)
    else none
  | some (.store .W32 s1 b1 o1), some (.store w2 _ b2 o2), some (.store .W32 s3 b3 o3) =>
    if b1 = b2 ∧ offDisjoint o1 .W32 o2 w2 = true then
      (pairStoreAux? .W32 s1 b1 o1 s3 b3 o3).map (d2, ·)
    else none
  | some (.store .W64 s1 b1 o1), some (.store w2 _ b2 o2), some (.store .W64 s3 b3 o3) =>
    if b1 = b2 ∧ offDisjoint o1 .W64 o2 w2 = true then
      (pairStoreAux? .W64 s1 b1 o1 s3 b3 o3).map (d2, ·)
    else none
  | _, _, _ => none

/-- Extract `(rd, rn, imm)` when `d` is the flag-free `ADD rd, rn, #imm` built by `mkAddImm64`. -/
def addImm64? : Directive → Option (XReg × XReg × Int64)
  | .instr ⟨.W64, .ADD_e (.low (.reg rd) .W64) (.low (.reg rn) .W64)
      (.imm { imm := .int64 imm, shift := .S0 })⟩ => some (rd, rn, imm)
  | _ => none

/-- Match `ADD rd, rb, #imm; STR/LDR t1, [rd]; STR/LDR t2, [rb, #o3]` (`rd ≠ rb`) ->
`[d1, STP/LDP [rb, #lo]]` by pairing the rebased first access `[rb, #imm]` with `[rb, #o3]`. -/
def pairStep3Add? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  match addImm64? d1, pairCand? d2 with
  | some (rd, rb, imm), some (.store w t1 b2 o2) =>
    if rd ≠ rb ∧ b2 = .low (.reg rd) .W64 ∧ o2 = 0 then
      (pairStep? (PairCand.store w t1 (.low (.reg rb) .W64) imm).toDir d3).map (d1, ·)
    else none
  | some (rd, rb, imm), some (.load w t1 b2 o2) =>
    if rd ≠ rb ∧ b2 = .low (.reg rd) .W64 ∧ o2 = 0 then
      (pairStep? (PairCand.load w t1 (.low (.reg rb) .W64) imm).toDir d3).map (d1, ·)
    else none
  | _, _ => none

/-- Combined `3 -> 2` peephole matcher (`indexed`, `movImm` hoist, commuting `LDR`/`STR`, and
`ADD`-rebased pairs). -/
def pairStep3? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  match pairStep3Idx? d1 d2 d3 with
  | some p => some p
  | none =>
    match pairStep3Mov? d1 d2 d3 with
    | some p => some p
    | none =>
      match pairStep3Mem? d1 d2 d3 with
      | some p => some p
      | none => pairStep3Add? d1 d2 d3

/-! ## Generalized Commuting Scan (`k ≤ 6`), Indexed-Addr CSE, and Struct-Cluster Anchoring -/

/-- Exact flag-free 64-bit `ADD rd, rn, #imm` (`0 ≤ imm < 4096`) matching `Arm64.AsmV2`. -/
def mkAddImm64 (rd rn : XReg) (imm : Int64) : Directive :=
  .instr ⟨.W64, .ADD_e (.low (.reg rd) .W64) (.low (.reg rn) .W64)
    (.imm { imm := .int64 imm, shift := .S0 })⟩

/-- Exact flag-free 64-bit `SUB rd, rn, #imm` (`0 ≤ imm < 4096`) matching `Arm64.AsmV2`. -/
def mkSubImm64 (rd rn : XReg) (imm : Int64) : Directive :=
  .instr ⟨.W64, .SUB_e (.low (.reg rd) .W64) (.low (.reg rn) .W64)
    (.imm { imm := .int64 imm, shift := .S0 })⟩

/-- Exact flag-free 64-bit register move `ORR rd, xzr, rs` (`mov rd, rs`). -/
def mkMov64 (rd rs : XReg) : Directive :=
  .instr ⟨.W64, .ORR_s (.low (.reg rd) .W64) (.low .XZR .W64)
    { reg := .low (.reg rs) .W64, amount := 0, shift := .LSL }⟩

/-- Extract `Option XReg` from a `RegOrZr` (`none` for `XZR`/`WZR`). -/
def regOrZrXReg? {w : RegWidth} : RegOrZr w → Option XReg
  | .low (.reg r) _ => some r
  | .low .XZR _ => none

/-- Extract read-register list (`0` or `1` element) from a `RegOrZr`. -/
def regOrZrReads {w : RegWidth} : RegOrZr w → List XRegOrSp
  | .low (.reg r) _ => [.reg r]
  | .low .XZR _ => []

/-- Extract read-register list from a `RegOrSp`. -/
def regOrSpReads {w : RegWidth} : RegOrSp w → List XRegOrSp
  | .low b _ => [b]

/-- Extract optional `XReg` destination from a `RegOrSp`, rejecting `SP` writes (`none`). -/
def regOrSpNonSpDst? {w : RegWidth} : RegOrSp w → Option XReg
  | .low (.reg r) _ => some r
  | .low .SP _ => none

/-- Extract pure read registers from an `ExtOrImmReg` (`none` if non-`int64` immediate). -/
def extOrImmReads? : ExtOrImmReg → Option (List XRegOrSp)
  | .imm { imm := .int64 _, .. } => some []
  | .imm _ => none
  | .ext { reg := ⟨_, r⟩, .. } => some (regOrZrReads r)

/-- Extract `(reads, write?)` for pure non-memory, non-`SP`-writing ALU (and pool-literal)
instructions whose immediates are `.int64 _`. Never modifies `dmem` or `SP`. -/
def aluRW? : Directive → Option (List XRegOrSp × Option XReg)
  | .instr ⟨_, .ADD_e dst rn rhs⟩ | .instr ⟨_, .SUB_e dst rn rhs⟩ =>
    match regOrSpNonSpDst? dst, extOrImmReads? rhs with
    | some rd, some r2 => some (regOrSpReads rn ++ r2, some rd)
    | _, _ => none
  | .instr ⟨_, .ADDS_e dst rn rhs⟩ | .instr ⟨_, .SUBS_e dst rn rhs⟩ =>
    match extOrImmReads? rhs with
    | some r2 => some (regOrSpReads rn ++ r2, regOrZrXReg? dst)
    | none => none
  | .instr ⟨_, .ADD_s dst rn sr⟩ | .instr ⟨_, .SUB_s dst rn sr⟩
  | .instr ⟨_, .ADDS_s dst rn sr⟩ | .instr ⟨_, .SUBS_s dst rn sr⟩
  | .instr ⟨_, .AND_s dst rn sr⟩ | .instr ⟨_, .ORR_s dst rn sr⟩
  | .instr ⟨_, .ORN_s dst rn sr⟩ | .instr ⟨_, .EOR_s dst rn sr⟩
  | .instr ⟨_, .BIC_s dst rn sr⟩ | .instr ⟨_, .EON_s dst rn sr⟩
  | .instr ⟨_, .ANDS_s dst rn sr⟩ | .instr ⟨_, .BICS_s dst rn sr⟩ =>
    some (regOrZrReads rn ++ regOrZrReads sr.reg, regOrZrXReg? dst)
  | .instr ⟨_, .AND_i dst rn (.int64 _)⟩ | .instr ⟨_, .ORR_i dst rn (.int64 _)⟩
  | .instr ⟨_, .EOR_i dst rn (.int64 _)⟩ =>
    match regOrSpNonSpDst? dst with
    | some rd => some (regOrZrReads rn, some rd)
    | none => none
  | .instr ⟨_, .ANDS_i dst rn (.int64 _)⟩ =>
    some (regOrZrReads rn, regOrZrXReg? dst)
  | .instr ⟨_, .MOVZ dst (.int64 _) _⟩ | .instr ⟨_, .MOVN dst (.int64 _) _⟩ =>
    some ([], regOrZrXReg? dst)
  | .instr ⟨_, .MOVK dst (.int64 _) _⟩ =>
    some (regOrZrReads dst, regOrZrXReg? dst)
  | .instr ⟨_, .UBFM dst src _ _⟩ | .instr ⟨_, .SBFM dst src _ _⟩
  | .instr ⟨_, .CLZ dst src⟩ | .instr ⟨_, .CLS dst src⟩ | .instr ⟨_, .RBIT dst src⟩
  | .instr ⟨_, .REV dst src⟩ | .instr ⟨_, .REV16 dst src⟩ | .instr ⟨_, .REV32 dst src⟩ =>
    some (regOrZrReads src, regOrZrXReg? dst)
  | .instr ⟨_, .EXTR dst s1 s2 _⟩
  | .instr ⟨_, .LSLV dst s1 s2⟩ | .instr ⟨_, .LSRV dst s1 s2⟩
  | .instr ⟨_, .ASRV dst s1 s2⟩ | .instr ⟨_, .RORV dst s1 s2⟩
  | .instr ⟨_, .SDIV dst s1 s2⟩ | .instr ⟨_, .UDIV dst s1 s2⟩
  | .instr ⟨_, .ADC dst s1 s2⟩ | .instr ⟨_, .ADCS dst s1 s2⟩
  | .instr ⟨_, .SBC dst s1 s2⟩ | .instr ⟨_, .SBCS dst s1 s2⟩
  | .instr ⟨_, .SMULH dst s1 s2⟩ | .instr ⟨_, .UMULH dst s1 s2⟩
  | .instr ⟨_, .CSEL dst s1 s2 _⟩ | .instr ⟨_, .CSINC dst s1 s2 _⟩
  | .instr ⟨_, .CSINV dst s1 s2 _⟩ | .instr ⟨_, .CSNEG dst s1 s2 _⟩ =>
    some (regOrZrReads s1 ++ regOrZrReads s2, regOrZrXReg? dst)
  | .instr ⟨_, .MADD dst s1 s2 s3⟩ | .instr ⟨_, .MSUB dst s1 s2 s3⟩
  | .instr ⟨_, .SMADDL dst s1 s2 s3⟩ | .instr ⟨_, .UMADDL dst s1 s2 s3⟩
  | .instr ⟨_, .SMSUBL dst s1 s2 s3⟩ | .instr ⟨_, .UMSUBL dst s1 s2 s3⟩ =>
    some (regOrZrReads s1 ++ regOrZrReads s2 ++ regOrZrReads s3, regOrZrXReg? dst)
  | .instr ⟨_, .CCMP_reg s1 s2 _ _⟩ | .instr ⟨_, .CCMN_reg s1 s2 _ _⟩ =>
    some (regOrZrReads s1 ++ regOrZrReads s2, none)
  | .instr ⟨_, .CCMP_imm s1 _ _ _⟩ | .instr ⟨_, .CCMN_imm s1 _ _ _⟩ =>
    some (regOrZrReads s1, none)
  | .instr ⟨_, .LDR dst (.lit (.pool { expr := .int64 _ }))⟩ =>
    some ([], regOrZrXReg? dst)
  | _ => none

/-- Normalized view of an unindexed `LDP`/`STP` directive for commuting scans. -/
inductive PairMemPair where
  | stp (w : RegWidth) (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (off : Int64)
  | ldp (w : RegWidth) (r1 r2 : RegOrZr w) (base : RegOrSp .W64) (off : Int64)

/-- Extract an unindexed `LDP`/`STP` pair memory op. -/
def pairMemPair? : Directive → Option PairMemPair
  | .instr ⟨w, .STP s1 s2 a⟩ =>
    (unindexedImm? a).map fun (b, o) => .stp w s1 s2 b o
  | .instr ⟨w, .LDP r1 r2 a⟩ =>
    (unindexedImm? a).map fun (b, o) => .ldp w r1 r2 b o
  | _ => none

/-- Extract pure read registers of an `AddrExpr` (`none` if non-`int64` immediate or Pre/Post). -/
def pureAddrReads? (a : AddrExpr) : Option (List XRegOrSp) :=
  match a.off with
  | .imm { imm := .int64 _, index := none } => some (regOrSpReads a.base)
  | .reg { reg := ⟨_, r⟩, .. } => some (regOrSpReads a.base ++ regOrZrReads r)
  | _ => none

/-- Extract `(reads, dst?)` for pure non-pair loads (`LDRB`, `LDRSB`, `LDRH`, `LDRSH`, `LDRSW`,
and register-indexed `LDR`) that never write memory and always commute with register-disjoint
`LDR` instructions. -/
def otherLoadRW? : Directive → Option (List XRegOrSp × Option XReg)
  | .instr ⟨_, .LDRB dst a⟩ | .instr ⟨_, .LDRSB dst a⟩
  | .instr ⟨_, .LDRH dst a⟩ | .instr ⟨_, .LDRSH dst a⟩
  | .instr ⟨_, .LDRSW dst (.addr a)⟩ =>
    (pureAddrReads? a).map fun rds => (rds, regOrZrXReg? dst)
  | .instr ⟨_, .LDR dst (.addr a)⟩ =>
    match a.off with
    | .reg { reg := ⟨_, r⟩, .. } =>
      some (regOrSpReads a.base ++ regOrZrReads r, regOrZrXReg? dst)
    | _ => none
  | _ => none

/-- Check whether `ox : Option XReg` conflicts with 64-bit base register `b`. -/
def optXRegConflictsBase (ox : Option XReg) (b : RegOrSp .W64) : Bool :=
  match ox, b with
  | some r, .low (.reg y) _ => decide (r = y)
  | _, _ => false

/-- Check whether `ox : Option XReg` conflicts with `r : RegOrZr w`. -/
def optXRegConflictsZr {w : RegWidth} (ox : Option XReg) (r : RegOrZr w) : Bool :=
  match ox, r with
  | some x, .low (.reg y) _ => decide (x = y)
  | _, _ => false

/-- Check whether `r : RegOrZr w` names a GP register present in `rds`. -/
def zrInReads {w : RegWidth} (r : RegOrZr w) (rds : List XRegOrSp) : Bool :=
  match r with
  | .low (.reg x) _ => rds.contains (.reg x)
  | .low .XZR _ => false

/-- Check whether `x : XReg` is NOT read by `d` (for pure mid-chunk instructions). -/
def dirNoReadReg (d : Directive) (x : XReg) : Bool :=
  match aluRW? d with
  | some (rds, _) => !(rds.contains (.reg x))
  | none =>
    match pairCand? d with
    | some (.store _ src b _) =>
      !regOrZrConflictsBase src (.low (.reg x) .W64) && b != .low (.reg x) .W64
    | some (.load _ _ b _) => b != .low (.reg x) .W64
    | none =>
      match pairMemPair? d with
      | some (.stp _ s1 s2 b _) =>
        !regOrZrConflictsBase s1 (.low (.reg x) .W64) &&
        !regOrZrConflictsBase s2 (.low (.reg x) .W64) &&
        b != .low (.reg x) .W64
      | some (.ldp _ _ _ b _) => b != .low (.reg x) .W64
      | none =>
        match otherLoadRW? d with
        | some (rds, _) => !(rds.contains (.reg x))
        | none => false

/-- Check whether `x : XReg` is NOT written by `d` (for pure mid-chunk instructions). -/
def dirNoWriteReg (d : Directive) (x : XReg) : Bool :=
  match aluRW? d with
  | some (_, wr?) => wr? != some x
  | none =>
    match pairCand? d with
    | some (.store ..) => true
    | some (.load _ dst _ _) => !regOrZrConflictsBase dst (.low (.reg x) .W64)
    | none =>
      match pairMemPair? d with
      | some (.stp ..) => true
      | some (.ldp _ r1 r2 _ _) =>
        !regOrZrConflictsBase r1 (.low (.reg x) .W64) &&
        !regOrZrConflictsBase r2 (.low (.reg x) .W64)
      | none =>
        match otherLoadRW? d with
        | some (_, wr?) => wr? != some x
        | none => false

/-- Check whether `d` neither reads nor writes `x : XReg` (and is a recognized pure mid op). -/
def dirNoTouchReg (d : Directive) (x : XReg) : Bool :=
  dirNoReadReg d x && dirNoWriteReg d x

/-- Check whether `d` unconditionally overwrites all 64 bits of `x : XReg` without reading `x`
(and is a pure non-faulting ALU or unindexed/other load). -/
def dirKillsReg (d : Directive) (x : XReg) : Bool :=
  match aluRW? d with
  | some (rds, some wr) => decide (wr = x) && !(rds.contains (.reg x))
  | _ =>
    match pairCand? d with
    | some (.load _ dst b _) =>
      regOrZrConflictsBase dst (.low (.reg x) .W64) && b != .low (.reg x) .W64
    | _ =>
      match otherLoadRW? d with
      | some (rds, some wr) => decide (wr = x) && !(rds.contains (.reg x))
      | _ => false

/-- True iff `c.toDir` and `d` provably commute (`[c.toDir, d] ↔ [d, c.toDir]`) in `armMach`. -/
def dirCommutesWithCand (c : PairCand) (d : Directive) : Bool :=
  match aluRW? d with
  | some (rds, wr?) =>
    match c with
    | .store _ src base _ =>
      !optXRegConflictsBase wr? base && !optXRegConflictsZr wr? src
    | .load _ dst base _ =>
      !optXRegConflictsBase wr? base && !optXRegConflictsZr wr? dst && !zrInReads dst rds
  | none =>
    match pairCand? d with
    | some c2 =>
      match c, c2 with
      | .load _ r1 b1 _, .load _ r2 b2 _ =>
        !regOrZrConflictsBase r1 b2 && !regOrZrConflictsBase r2 b1 && !regOrZrConflictsReg r1 r2
      | .store w1 _ b1 o1, .store w2 _ b2 o2 =>
        decide (b1 = b2) && offDisjoint o1 w1 o2 w2
      | .store w1 s1 b1 o1, .load w2 r2 b2 o2 =>
        decide (b1 = b2) && offDisjoint o1 w1 o2 w2 &&
          !regOrZrConflictsBase r2 b1 && !regOrZrConflictsReg r2 s1
      | .load w1 r1 b1 o1, .store w2 s2 b2 o2 =>
        decide (b1 = b2) && offDisjoint o1 w1 o2 w2 &&
          !regOrZrConflictsBase r1 b2 && !regOrZrConflictsReg r1 s2
    | none =>
      match pairMemPair? d with
      | some p2 =>
        match c, p2 with
        | .load _ r1 b1 _, .ldp _ t1 t2 b2 _ =>
          !regOrZrConflictsBase r1 b2 && !regOrZrConflictsBase t1 b1 &&
          !regOrZrConflictsBase t2 b1 && !regOrZrConflictsReg r1 t1 &&
          !regOrZrConflictsReg r1 t2
        | .store w1 _ b1 o1, .stp w2 _ _ b2 o2 =>
          decide (b1 = b2) &&
            offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat)
        | .store w1 s1 b1 o1, .ldp w2 t1 t2 b2 o2 =>
          decide (b1 = b2) &&
            offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat) &&
            !regOrZrConflictsBase t1 b1 && !regOrZrConflictsBase t2 b1 &&
            !regOrZrConflictsReg t1 s1 && !regOrZrConflictsReg t2 s1
        | .load w1 r1 b1 o1, .stp w2 s1 s2 b2 o2 =>
          decide (b1 = b2) &&
            offDisjointBytes o1 (regWidthScale w1).toNat o2 (2 * (regWidthScale w2).toNat) &&
            !regOrZrConflictsBase r1 b2 && !regOrZrConflictsReg r1 s1 &&
            !regOrZrConflictsReg r1 s2
      | none =>
        match c, otherLoadRW? d with
        | .load _ r1 b1 _, some (rds, wr?) =>
          !zrInReads r1 rds && !optXRegConflictsBase wr? b1 && !optXRegConflictsZr wr? r1
        | _, _ => false

/-- True iff `d` is a pure instruction recognized by `pairWindow?` (ALU, `PairCand`, `LDP`/`STP`,
or non-pair load). Always implies `(∃ i, d = .instr i) ∧ isPairMidDir d = true`. -/
def isPureMidElem (d : Directive) : Bool :=
  (aluRW? d).isSome || (pairCand? d).isSome || (pairMemPair? d).isSome || (otherLoadRW? d).isSome

/-- Bounded `k ≤ 6` commuting split matcher (`3 ≤ orig.length ≤ 8`): returns `(sinkMid, dp, mid)`
where `orig = d1 :: mid ++ [d2]`, `pairStep? d1 d2 = some dp`, and `sinkMid = true` means `c2`
commutes left across `mid` (`dp :: mid`, preferred so `mid` can keep pairing with following ops)
while `sinkMid = false` means `c1` commutes right across `mid` (`mid ++ [dp]`). -/
def pairGapSplit? (orig : List Directive) : Option (Bool × Directive × List Directive) :=
  if 3 ≤ orig.length ∧ orig.length ≤ 8 then
    match orig with
    | d1 :: tail =>
      match tail.reverse with
      | d2 :: midRev =>
        let mid := midRev.reverse
        match pairCand? d1, pairCand? d2, pairStep? d1 d2 with
        | some c1, some c2, some dp =>
          if mid.all (dirCommutesWithCand c2) then some (true, dp, mid)
          else if mid.all (dirCommutesWithCand c1) then some (false, dp, mid)
          else none
        | _, _, _ => none
      | [] => none
    | [] => none
  else none

/-- O(min n ds.length) check for `n ≤ ds.length` without traversing the full directive list. -/
def hasLenAtLeast {α : Type} : Nat → List α → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, _ :: rest => hasLenAtLeast n rest

/-- Fast O(k) pre-filter: true iff `c0` has a same-kind, same-width, same-base `PairCand`
within the next `n` instructions of `rest` that satisfies `pairStep?`. -/
def hasGapPartner (d0 : Directive) (c0 : PairCand) : Nat → List Directive → Bool
  | 0, _ | _, [] => false
  | n + 1, d :: rest =>
    let hit := match c0, pairCand? d with
      | .store w1 _ b1 _, some (.store w2 _ b2 _) =>
        w1 == w2 && b1 == b2 && (pairStep? d0 d).isSome
      | .load w1 _ b1 _, some (.load w2 _ b2 _) =>
        w1 == w2 && b1 == b2 && (pairStep? d0 d).isSome
      | _, _ => false
    hit || hasGapPartner d0 c0 n rest

/-- True iff `pairGapSplit? orig` succeeds and its paired offset is `2 * scale`-aligned
(e.g. `#0/#8` for `.W64` or `#0/#4` for `.W32`), avoiding stranding adjacent offsets. -/
def pairGapAligned (orig : List Directive) : Bool :=
  match pairGapSplit? orig with
  | some (_, .instr ⟨w, .STP _ _ a⟩, _) | some (_, .instr ⟨w, .LDP _ _ a⟩, _) =>
    match unindexedImm? a with
    | some (_, lo) => decide (lo.toInt % (2 * regWidthScale w) = 0)
    | none => false
  | _ => false

/-- Scan `ds` for the shortest gap `k ∈ [1, 6]` matching `pairGapSplit?`,
preferring `2 * scale`-aligned pairs first to avoid stranding adjacent offsets. -/
def findGapLen? : List Directive → Option Nat
  | d0 :: d1 :: rest =>
    match pairCand? d0 with
    | none => none
    | some c0 =>
      if !hasGapPartner d0 c0 6 rest then none
      else
        let ds8 := d0 :: d1 :: rest.take 6
        let n := ds8.length
        let rec go (alignedOnly : Bool) : Nat → Option Nat
          | 0 => none
          | k + 1 =>
            let len := 8 - k
            if len ≤ n &&
               (if alignedOnly then pairGapAligned (ds8.take len)
                else (pairGapSplit? (ds8.take len)).isSome) then some len
            else go alignedOnly k
        match go true 6 with
        | some len => some len
        | none => go false 6
  | _ => none

/-- Fuel-bounded structurally recursive worker for `pairLocal` (kernel-reducible). -/
def pairLocalAux : Nat → List Directive → List Directive
  | 0, ds => ds
  | _, [] => []
  | _, [d] => [d]
  | fuel + 1, d1 :: d2 :: rest =>
    match pairStep? d1 d2 with
    | some dp => dp :: pairLocalAux fuel rest
    | none =>
      let ds := d1 :: d2 :: rest
      match findGapLen? ds with
      | some len =>
        if 3 ≤ len ∧ len ≤ ds.length then
          match pairGapSplit? (ds.take len) with
          | some (true, dp, mid) => dp :: pairLocalAux fuel (mid ++ ds.drop len)
          | some (false, dp, mid) =>
            pairLocalAux fuel mid ++ [dp] ++ pairLocalAux fuel (ds.drop len)
          | none => d1 :: pairLocalAux fuel (d2 :: rest)
        else d1 :: pairLocalAux fuel (d2 :: rest)
      | none => d1 :: pairLocalAux fuel (d2 :: rest)

/-- Local pairing pass (`pairStep?` + commuting `pairGapSplit?` with sinking into `rest` and
recursive pairing of hoisted `mid`), used inside windows and shifted struct-anchor clusters. -/
def pairLocal (ds : List Directive) : List Directive :=
  pairLocalAux ds.length ds

/-- Two-pass local pairing so pairs exposed after a first commuting hoist/sink also fuse. -/
def pairLocal2 (ds : List Directive) : List Directive :=
  pairLocal (pairLocal ds)

/-- Windowed multi-pair commuting matcher (`3 ≤ orig.length ≤ 16`): runs `pairLocal2` over a
pure window starting and ending at `PairCand`s whenever it strictly reduces instruction count. -/
def pairWindow? (orig : List Directive) : Option (List Directive) :=
  if 3 ≤ orig.length ∧ orig.length ≤ 16 then
    match orig, orig.reverse with
    | d0 :: _, dLast :: _ =>
      if (pairCand? d0).isSome && (pairCand? dLast).isSome && orig.all isPureMidElem then
        let out := pairLocal2 orig
        if 1 ≤ out.length && out.length < orig.length then some out else none
      else none
    | _, _ => none
  else none

/-- Convert an `ExtendAmount` in `E0..E3` to `MemExtendAmount`. -/
def extToMemExt? : ExtendAmount → Option MemExtendAmount
  | .E0 => some .E0 | .E1 => some .E1 | .E2 => some .E2 | .E3 => some .E3 | .E4 => none

/-- Convert an `Int64` shift in `0..3` to `MemExtendAmount`. -/
def int64ToMemExt? (i : Int64) : Option MemExtendAmount :=
  if i == 0 then some .E0
  else if i == 1 then some .E1
  else if i == 2 then some .E2
  else if i == 3 then some .E3
  else none

/-- Extract `(rd, rb, ri, zext, amt)` from a flag-free 64-bit indexed address computation
`ADD rd, rb, ri, lsl #amt` or `ADD rd, rb, wi, uxtw #amt`. -/
def addIdxExpr? : Directive → Option (XReg × XReg × XReg × Bool × MemExtendAmount)
  | .instr ⟨.W64, .ADD_s (.low (.reg rd) .W64) (.low (.reg rb) .W64)
      { reg := .low (.reg ri) .W64, amount := sh, shift := .LSL }⟩ =>
    (int64ToMemExt? sh).map fun amt => (rd, rb, ri, false, amt)
  | .instr ⟨.W64, .ADD_e (.low (.reg rd) .W64) (.low (.reg rb) .W64)
      (.ext { reg := ⟨.W32, .low (.reg ri) .W32⟩, ext := { type := .UXTW, amount := eamt } })⟩ =>
    (extToMemExt? eamt).map fun amt => (rd, rb, ri, true, amt)
  | _ => none

/-- Rebase a `PairCand` directive to base `newBase` (preserving width, transfer reg, offset). -/
def rebaseCandDir (newBase : RegOrSp .W64) : PairCand → Directive
  | .store w src _ off => .instr ⟨w, .STR src (mkUnindexedImm newBase off)⟩
  | .load w dst _ off => .instr ⟨w, .LDR dst (.addr (mkUnindexedImm newBase off))⟩

/-- Duplicate `ADD rd, rb, ri, lsl/uxtw #amt` CSE + `LDP`/`STP` pairing (e.g.
`kissat_search_propagate` `ad20..ad30`): matches `d_add1 :: pre ++ [d_mem1, d_add2, d_mem2]`
(`4 ≤ orig.length ≤ 8`) where `d_add2` recomputes the identical address into `rd2`, rebases
`d_mem2` onto `rd1`, pairs `[d_mem1, d_mem2']`, and replaces `d_add2` with `mov rd2, rd1`
(or drops it entirely when `d_mem2` overwrites `rd2`). -/
def pairDupAddIdx? (orig : List Directive) : Option (List Directive) :=
  if 4 ≤ orig.length ∧ orig.length ≤ 8 then
    match orig with
    | dAdd1 :: rest =>
      match rest.reverse with
      | dMem2 :: dAdd2 :: dMem1 :: preRev =>
        let pre := preRev.reverse
        match addIdxExpr? dAdd1, addIdxExpr? dAdd2, pairCand? dMem1, pairCand? dMem2 with
        | some (rd1, rb1, ri1, z1, a1), some (rd2, rb2, ri2, z2, a2), some c1, some c2 =>
          if rd1 != rb1 && rd1 != ri1 && rd2 != rd1 &&
             rb1 == rb2 && ri1 == ri2 && z1 == z2 && a1 == a2 &&
             pre.all (fun d => dirNoWriteReg d rd1 && dirNoWriteReg d rb1 && dirNoWriteReg d ri1) &&
             dirNoWriteReg dMem1 rd1 && dirNoWriteReg dMem1 rb1 && dirNoWriteReg dMem1 ri1 then
            let b1 : RegOrSp .W64 := .low (.reg rd1) .W64
            let b2 : RegOrSp .W64 := .low (.reg rd2) .W64
            let baseOk := match c1, c2 with
              | .store _ _ cb1 _, .store _ _ cb2 _ => decide (cb1 = b1 ∧ cb2 = b2)
              | .load _ _ cb1 _, .load _ _ cb2 _ => decide (cb1 = b1 ∧ cb2 = b2)
              | _, _ => false
            if baseOk then
              match pairStep? dMem1 (rebaseCandDir b1 c2) with
              | some dp =>
                match c1, c2 with
                | .load _ r1 _ _, .load _ r2 _ _ =>
                  if regOrZrConflictsBase r2 b2 then
                    some (dAdd1 :: (pre ++ [dp]))
                  else if !regOrZrConflictsBase r1 b1 && !regOrZrConflictsBase r2 b1 then
                    some (dAdd1 :: (pre ++ [dp, mkMov64 rd2 rd1]))
                  else if !regOrZrConflictsBase r1 b2 then
                    some (dAdd1 :: (pre ++ [mkMov64 rd2 rd1, dp]))
                  else none
                | .store _ s1 _ _, .store _ s2 _ _ =>
                  if !regOrZrConflictsBase s2 b2 then
                    some (dAdd1 :: (pre ++ [dp, mkMov64 rd2 rd1]))
                  else if !regOrZrConflictsBase s1 b2 then
                    some (dAdd1 :: (pre ++ [mkMov64 rd2 rd1, dp]))
                  else none
                | _, _ => none
              | none => none
            else none
          else none
        | _, _, _, _ => none
      | _ => none
    | [] => none
  else none

/-- True iff `o` exceeds the direct 7-bit scaled `LDP`/`STP` upper limit for width `w` and fits in
an unshifted 12-bit `ADD` immediate (`< 4096`). -/
def isOobAnchorOff (w : RegWidth) (o : Int64) : Bool :=
  let hi : Int := if w == .W32 then 252 else 504
  decide (hi < o.toInt ∧ o.toInt < 4096)

/-- Check that shifting offset `o` by `-anchor` yields a non-negative, width-aligned offset
within the signed 7-bit pair limit (`≤ 252` for `.W32`, `≤ 504` for `.W64`). -/
def shiftedOffOk (anchor : Int64) (w : RegWidth) (o : Int64) : Bool :=
  let d := o.toInt - anchor.toInt
  let sc := regWidthScale w
  let hi : Int := if w == .W32 then 252 else 504
  decide (0 ≤ d ∧ d ≤ hi ∧ d % sc = 0)

/-- Rewrite a `PairCand` on `xb` to `[ra, #(o - anchor)]`, leaving pure ALU ops untouched. -/
def shiftAnchorDir (ra xb : XReg) (anchor : Int64) (d : Directive) : Directive :=
  match pairCand? d with
  | some (.store w src b o) =>
    if b == .low (.reg xb) .W64 then
      .instr ⟨w, .STR src (mkUnindexedImm (.low (.reg ra) .W64) (o - anchor))⟩
    else d
  | some (.load w dst b o) =>
    if b == .low (.reg xb) .W64 then
      .instr ⟨w, .LDR dst (.addr (mkUnindexedImm (.low (.reg ra) .W64) (o - anchor)))⟩
    else d
  | none => d

/-- Compute a valid anchor offset (`0 < anchor < 4096`, aligned to 8 if any `.W64` op is present)
from a cluster of directives on base `xb`. -/
def clusterAnchorOff? (xb : XReg) (cl : List Directive) : Option Int64 :=
  let info := cl.foldl (fun (acc : Option Int × Bool) d =>
    match pairCand? d with
    | some (.store w _ b o) | some (.load w _ b o) =>
      if b == .low (.reg xb) .W64 then
        let m' := match acc.1 with | none => some o.toInt | some cur => some (min cur o.toInt)
        (m', acc.2 || (w == .W64))
      else acc
    | none => acc) (none, false)
  match info.1 with
  | none => none
  | some minO =>
    let align : Int := if info.2 then 8 else 4
    let a := minO - (minO % align)
    if 0 < a ∧ a < 4096 then some (Int64.ofInt a) else none

/-- Check whether every directive `d` in `cl` is either a valid shifted `PairCand` on `xb` or a
pure ALU op (`aluRW?`) not writing `xb`. -/
def validAnchorElem (xb : XReg) (anchor : Int64) (d : Directive) : Bool :=
  match pairCand? d with
  | some (.store w _ b o) => decide (b = .low (.reg xb) .W64) && shiftedOffOk anchor w o
  | some (.load w dst b o) =>
    decide (b = .low (.reg xb) .W64) && shiftedOffOk anchor w o &&
      !regOrZrConflictsBase dst (.low (.reg xb) .W64)
  | none =>
    match aluRW? d with
    | some (_, wr?) => wr? != some xb
    | none => false

/-- Check whether every directive `d` in `cl` is either a valid shifted `PairCand` on `xb`
whose value/dest does not touch `xb`, or a pure ALU op neither reading nor writing `xb`. -/
def validAnchorSelfElem (xb : XReg) (anchor : Int64) (d : Directive) : Bool :=
  match pairCand? d with
  | some (.store w src b o) =>
    decide (b = .low (.reg xb) .W64) && shiftedOffOk anchor w o &&
      !regOrZrConflictsBase src (.low (.reg xb) .W64)
  | some (.load w dst b o) =>
    decide (b = .low (.reg xb) .W64) && shiftedOffOk anchor w o &&
      !regOrZrConflictsBase dst (.low (.reg xb) .W64)
  | none =>
    match aluRW? d with
    | some (rds, wr?) => !(rds.contains (.reg xb)) && wr? != some xb
    | none => false

/-- Extract `(xb, o0)` when `d` is an out-of-range `PairCand` on GPR base `xb` (`< 4096`). -/
def oobCandBaseOff? (d : Directive) : Option (XReg × Int64) :=
  match pairCand? d with
  | some (.store w _ (.low (.reg xb) .W64) o0) =>
    if isOobAnchorOff w o0 then some (xb, o0) else none
  | some (.load w _ (.low (.reg xb) .W64) o0) =>
    if isOobAnchorOff w o0 then some (xb, o0) else none
  | _ => none

/-- Check the `init` prefix of Mode 3A (self-anchored `LDR` cluster). -/
def pairAnchorSelfInitOk (ra xb : XReg) (anchor : Int64) (init : List Directive) : Bool :=
  if ra == xb then init.all (validAnchorSelfElem xb anchor)
  else init.all (fun d => validAnchorElem xb anchor d && dirNoTouchReg d ra)

/-- Check Mode 3A (self-anchored `LDR` cluster): `orig` starts with an OOB `PairCand` on `xb`,
ends with `LDR ra, [xb, #oLast]` (either `ra ≠ xb` untouched in `init`, or `ra = xb` used only
as base in `init`), and shifting to `ra` + `pairLocal2` strictly saves insns
(`1 + paired.length < orig.length`). -/
def pairAnchorSelf? (orig : List Directive) : Option (List Directive) :=
  if 3 ≤ orig.length ∧ orig.length ≤ 32 then
    match orig, orig.reverse with
    | d0 :: _, dLast :: initRev =>
      match oobCandBaseOff? d0, pairCand? dLast with
      | some (xb0, _), some (.load wLast (.low (.reg ra) _) (.low (.reg xb) .W64) oLast) =>
        if xb0 == xb then
          match clusterAnchorOff? xb orig with
          | none => none
          | some anchor =>
            if shiftedOffOk anchor wLast oLast &&
                pairAnchorSelfInitOk ra xb anchor initRev.reverse then
              let paired := pairLocal2 (orig.map (shiftAnchorDir ra xb anchor))
              if 1 + paired.length < orig.length then
                some (mkAddImm64 ra xb anchor :: paired) else none
            else none
        else none
      | _, _ => none
    | _, _ => none
  else none

/-- Candidate anchor registers for Mode 3B killed-register anchoring (preferring scratch `X16`,
then `X17`, then caller-saved GPRs). -/
def anchorKillCands : List XReg :=
  [.X16, .X17, .X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15]

/-- Split a prefix before `kill_ra` into `(cluster, mid)` where `cluster` is the maximal prefix of
`validAnchorElem xb anchor` directives trimmed to end at a `PairCand`. -/
def splitClusterMid (xb : XReg) (anchor : Int64) (ds : List Directive) :
    List Directive × List Directive :=
  let rec takeValid : List Directive → List Directive → List Directive × List Directive
    | [], acc => (acc.reverse, [])
    | d :: rest, acc =>
      if validAnchorElem xb anchor d then takeValid rest (d :: acc)
      else (acc.reverse, d :: rest)
  let (cand, rest) := takeValid ds []
  let rec trimRev : List Directive → List Directive → List Directive × List Directive
    | [], midAcc => ([], midAcc)
    | d :: revRest, midAcc =>
      if (pairCand? d).isSome then ((d :: revRest).reverse, midAcc)
      else trimRev revRest (d :: midAcc)
  let (cl, trail) := trimRev cand.reverse []
  (cl, trail ++ rest)

/-- Helper for Mode 3B given explicit `(prefix, killDir, tail)` decomposition. -/
def pairAnchorKilledAux? (pref : List Directive) (killDir : Directive) (tail : List Directive) :
    Option (List Directive) :=
  match pref with
  | [] => none
  | d0 :: _ =>
    match oobCandBaseOff? d0 with
    | none => none
    | some (xb, o0) =>
      match clusterAnchorOff? xb (pref.takeWhile fun d =>
          match pairCand? d with
          | some (.store _ _ b o) | some (.load _ _ b o) =>
            decide (b = .low (.reg xb) .W64) &&
            decide (o0.toInt - 252 ≤ o.toInt ∧ o.toInt ≤ o0.toInt + 504)
          | none => (aluRW? d).isSome) with
      | none => none
      | some anchor =>
        let (cl, mid) := splitClusterMid xb anchor pref
        if 3 ≤ cl.length && cl.length ≤ 32 && mid.length ≤ 16 then
          match anchorKillCands.find? fun ra =>
            ra != xb && dirKillsReg killDir ra && cl.all (dirNoTouchReg · ra) &&
            mid.all (dirNoReadReg · ra) with
          | none => none
          | some ra =>
            let paired := pairLocal2 (cl.map (shiftAnchorDir ra xb anchor))
            if 1 + paired.length < cl.length then
              some (mkAddImm64 ra xb anchor :: (paired ++ mid ++ [killDir] ++ tail)) else none
        else none

/-- Check Mode 3B (killed-register anchoring): `orig` is `cl ++ mid ++ [killDir, dLast]` (preferred
when `killDir` precedes `dLast`) or `cl ++ mid ++ [killDir]` (when `killDir` is `pairCand?`). -/
def pairAnchorKilled? (orig : List Directive) : Option (List Directive) :=
  if 4 ≤ orig.length ∧ orig.length ≤ 50 then
    match orig.reverse with
    | dLast :: pref1Rev =>
      if (pairCand? dLast).isSome then
        let tryPrev := match pref1Rev with
          | dKill :: pref2Rev => pairAnchorKilledAux? pref2Rev.reverse dKill [dLast]
          | [] => none
        match tryPrev with
        | some out => some out
        | none => pairAnchorKilledAux? pref1Rev.reverse dLast []
      else none
    | [] => none
  else none

/-- Check Mode 3C (reversible base-shift anchoring): `orig` starts with an OOB `PairCand` on `xb`,
ends with a `PairCand` on `xb`, no instruction in `orig` touches `xb` except as base `[xb, #o]`,
and `ADD xb, xb, #anchor; pairLocal2 shifted; SUB xb, xb, #anchor` strictly saves instructions
(`2 + paired.length < orig.length`, i.e., `≥ 3` pairs). -/
def pairAnchorRev? (orig : List Directive) : Option (List Directive) :=
  if 5 ≤ orig.length ∧ orig.length ≤ 32 then
    match orig, orig.reverse with
    | d0 :: _, dLast :: _ =>
      match oobCandBaseOff? d0, pairCand? dLast with
      | some (xb, _), some _ =>
        match clusterAnchorOff? xb orig with
        | none => none
        | some anchor =>
          if orig.all (validAnchorSelfElem xb anchor) then
            let paired := pairLocal2 (orig.map (shiftAnchorDir xb xb anchor))
            if 2 + paired.length < orig.length then
              some (mkAddImm64 xb xb anchor :: (paired ++ [mkSubImm64 xb xb anchor])) else none
          else none
      | _, _ => none
    | _, _ => none
  else none

/-- Combined out-of-range struct-cluster anchoring matcher (Modes 3A, 3B, 3C). -/
def pairAnchorCluster? (orig : List Directive) : Option (List Directive) :=
  match pairAnchorSelf? orig with
  | some out => some out
  | none => match pairAnchorKilled? orig with | some out => some out | none => pairAnchorRev? orig

/-- True iff `d` is a pure 32/64-bit `LDR`/`STR` with unindexed immediate or register offset. -/
def isPurePairMem : Directive → Bool
  | .instr ⟨_, .STR _ a⟩ | .instr ⟨_, .LDR _ (.addr a)⟩ => isPureUnindexedAddr a
  | _ => false

/-- Extract `(w, rd, rn, immr, imms)` when `d` is `UBFM rd, rn, #immr, #imms` on GPRs. -/
def ubfmReg? : Directive → Option (RegWidth × XReg × XReg × Nat × Nat)
  | .instr ⟨w, .UBFM (.low (.reg rd) _) (.low (.reg rn) _) immr imms⟩ =>
    some (w, rd, rn, immr, imms)
  | _ => none

/-- Extract `(w, rd, rn, imv, sh)` when `d` is `ADD_e rd, rn, #imv, sh` on GPRs. -/
def addImmShiftReg? : Directive → Option (RegWidth × XReg × XReg × Int64 × ImmShift)
  | .instr ⟨w, .ADD_e (.low (.reg rd) _) (.low (.reg rn) _)
      (.imm { imm := .int64 imv, shift := sh })⟩ =>
    some (w, rd, rn, imv, sh)
  | _ => none

/-- Match `[UBFM rd1, rn, immr, imms; mid; UBFM rd2, rn, immr, imms; ADD_e rd2, rd2, #imm; dMem]`
(where `rd1 ≠ rn`, `mid` does not write `rd1` or `rn`, and `dMem` is a pure memory op) ->
`[UBFM rd1, rn, immr, imms; mid; ADD_e rd2, rd1, #imm; dMem]`. Eliminates duplicate `lsl` before
`add #1` in `kitten_propagate` / `kitten_flip_literal`. -/
def pairDupUbfmAdd? (orig : List Directive) : Option (List Directive) :=
  match orig with
  | [d1, dMid, d3, d4, d5] =>
    match ubfmReg? d1, ubfmReg? d3, addImmShiftReg? d4 with
    | some (w1, rd1, rn1, immr1, imms1), some (w3, rd2, rn3, immr3, imms3),
      some (w4, rd4, rn4, imv, sh) =>
      if w1 = w3 ∧ w1 = w4 ∧ rn1 = rn3 ∧ rd1 ≠ rn1 ∧ immr1 = immr3 ∧ imms1 = imms3 ∧
         rd4 = rd2 ∧ rn4 = rd2 ∧
         dirNoWriteReg dMid rd1 = true ∧ dirNoWriteReg dMid rn1 = true ∧
         isPurePairMem d5 = true then
        some [d1, dMid,
          .instr ⟨w1, .ADD_e (.low (.reg rd2) w1) (.low (.reg rd1) w1)
            (.imm { imm := .int64 imv, shift := sh })⟩, d5]
      else none
    | _, _, _ => none
  | _ => none

/-- Unified multi-directive block peephole (`OOB anchor`, `dup ADD_idx CSE`, `dup UBFM+ADD`, or
`k ≤ 6` window). -/
def pairBlock? (orig : List Directive) : Option (List Directive) :=
  match pairAnchorCluster? orig with
  | some out => some out
  | none =>
    match pairDupAddIdx? orig with
    | some out => some out
    | none =>
      match pairDupUbfmAdd? orig with
      | some out => some out
      | none => pairWindow? orig

def trimCandRevLen : List Directive → Nat
  | [] => 0
  | d :: rev => if (pairCand? d).isSome then rev.length + 1 else trimCandRevLen rev

def findKillAnchorLen (ds : List Directive) (clLen : Nat) : Nat → Option Nat :=
  let ds50 := ds.take 50; let n := ds50.length
  let rec go : Nat → Option Nat
    | 0 => none
    | rem + 1 =>
      let kIdx := clLen + (16 - rem)
      if kIdx < n then
        let len1 := kIdx + 1; let len2 := kIdx + 2
        if len1 ≤ n && (pairAnchorKilled? (ds50.take len1)).isSome then some len1
        else if len2 ≤ n && (pairAnchorKilled? (ds50.take len2)).isSome then some len2
        else go rem
      else none
  go

def findDupAddLen (ds : List Directive) : Nat → Option Nat :=
  let ds8 := ds.take 8; let n := ds8.length
  if !((ds8.drop 2).any fun d => (addIdxExpr? d).isSome) then fun _ => none
  else let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 => let len := 8 - k
      if len ≤ n && (pairDupAddIdx? (ds8.take len)).isSome then some len else go k
    go

def findWindowLen? (ds : List Directive) : Option Nat :=
  match findGapLen? ds with
  | none => none
  | some gLen =>
    let winLen := trimCandRevLen ((ds.take 12).takeWhile isPureMidElem).reverse
    if gLen < winLen && (pairWindow? (ds.take winLen)).isSome then some winLen else some gLen

/-- Fast O(1)-lookahead block length finder returning `some len` (`2 ≤ len ≤ ds.length`) when
`pairBlock? (ds.take len)` succeeds. -/
def findBlockLen? (ds : List Directive) : Option Nat :=
  match ds with
  | [] => none
  | d0 :: _ =>
    match oobCandBaseOff? d0 with
    | some (xb, o0) =>
      let raw := (ds.take 32).takeWhile fun d =>
        match pairCand? d with
        | some (.store w' _ b o) | some (.load w' _ b o) =>
          decide (b = .low (.reg xb) .W64) &&
          decide (o0.toInt - 252 ≤ o.toInt ∧ o.toInt ≤ o0.toInt + 504) &&
          decide (0 < o.toInt ∧ o.toInt < 4096) && decide (o.toInt % regWidthScale w' = 0)
        | none => match aluRW? d with | some (_, wr?) => wr? != some xb | none => false
      let clLen := trimCandRevLen raw.reverse
      if 3 ≤ clLen then
        if (pairAnchorSelf? (ds.take clLen)).isSome then some clLen
        else match findKillAnchorLen ds clLen 17 with
          | some l => some l
          | none => if 5 ≤ clLen && (pairAnchorRev? (ds.take clLen)).isSome then some clLen
            else findWindowLen? ds
      else findWindowLen? ds
    | none =>
      if (pairCand? d0).isSome then findWindowLen? ds
      else if (addIdxExpr? d0).isSome then findDupAddLen ds 5
      else if (pairDupUbfmAdd? (ds.take 5)).isSome then some 5
      else none

/-- Check whether `ds` has a multi-pair block saving `≥ 2` insns (preferred over `3 -> 2`). -/
def findMultiBlockLen? (ds : List Directive) : Option Nat :=
  match findBlockLen? ds with
  | none => none
  | some len =>
    if 4 ≤ len && hasLenAtLeast len ds then
      match pairBlock? (ds.take len) with
      | some out => if out.length + 2 ≤ len then some len else none
      | none => none
    else none

/-- Fuel-bounded worker for `pairDirs` (structurally recursive on `fuel`). -/
def pairDirsAux : Nat → List Directive → List Directive
  | 0, ds => ds
  | _, [] => []
  | _, [d] => [d]
  | _, [d1, d2] => match pairStep? d1 d2 with | some dp => [dp] | none => [d1, d2]
  | fuel + 1, d1 :: d2 :: d3 :: rest =>
    match pairStep? d1 d2 with
    | some dp => dp :: pairDirsAux fuel (d3 :: rest)
    | none =>
      let ds := d1 :: d2 :: d3 :: rest
      match pairStep3? d1 d2 d3 with
      | some (dp1, dp2) =>
        match findMultiBlockLen? ds with
        | some len => match pairBlock? (ds.take len) with
          | some out => out ++ pairDirsAux fuel (ds.drop len)
          | none => dp1 :: dp2 :: pairDirsAux fuel rest
        | none => dp1 :: dp2 :: pairDirsAux fuel rest
      | none =>
        match findBlockLen? ds with
        | some len => match pairBlock? (ds.take len) with
          | some out => out ++ pairDirsAux fuel (ds.drop len)
          | none => d1 :: pairDirsAux fuel (d2 :: d3 :: rest)
        | none => d1 :: pairDirsAux fuel (d2 :: d3 :: rest)

/-- Linear pass replacing pairable `2 -> 1`, `3 -> 2`, and generalized `m -> n` (`k ≤ 6` window,
duplicate `ADD_idx` CSE, and OOB struct-cluster anchor) windows with `STP`/`LDP`. -/
def pairDirs : List Directive → List Directive | [] => [] | ds => pairDirsAux ds.length ds

/-- Chunk witnessing whether directives stayed `.single`, fused `2 -> 1` (`.paired`),
fused `3 -> 2` (`.paired3`), or fused `m -> n` via `pairBlock?` (`.block`). -/
inductive PairChunk where
  | single (d : Directive)
  | paired (d1 d2 dp : Directive) (h : pairStep? d1 d2 = some dp)
  | paired3 (d1 d2 d3 dp1 dp2 : Directive) (h : pairStep3? d1 d2 d3 = some (dp1, dp2))
  | block (orig out : List Directive) (h : pairBlock? orig = some out)

/-- Original directive slice represented by a `PairChunk`. -/
def PairChunk.orig : PairChunk → List Directive
  | .single d => [d] | .paired d1 d2 _ _ => [d1, d2]
  | .paired3 d1 d2 d3 _ _ _ => [d1, d2, d3] | .block orig _ _ => orig

/-- Output directive slice produced by a `PairChunk`. -/
def PairChunk.out : PairChunk → List Directive
  | .single d => [d] | .paired _ _ dp _ => [dp]
  | .paired3 _ _ _ dp1 dp2 _ => [dp1, dp2] | .block _ out _ => out

/-- Fuel-bounded worker for `pairChunks` (structurally recursive on `fuel`). -/
def pairChunksAux : Nat → List Directive → List PairChunk
  | 0, ds => ds.map .single
  | _, [] => []
  | _, [d] => [.single d]
  | _, [d1, d2] => match h : pairStep? d1 d2 with
    | some dp => [.paired d1 d2 dp h] | none => [.single d1, .single d2]
  | fuel + 1, d1 :: d2 :: d3 :: rest =>
    match h : pairStep? d1 d2 with
    | some dp => .paired d1 d2 dp h :: pairChunksAux fuel (d3 :: rest)
    | none =>
      let ds := d1 :: d2 :: d3 :: rest
      match h3 : pairStep3? d1 d2 d3 with
      | some (dp1, dp2) => match findMultiBlockLen? ds with
        | some len => match hb : pairBlock? (ds.take len) with
          | some out => .block (ds.take len) out hb :: pairChunksAux fuel (ds.drop len)
          | none => .paired3 d1 d2 d3 dp1 dp2 h3 :: pairChunksAux fuel rest
        | none => .paired3 d1 d2 d3 dp1 dp2 h3 :: pairChunksAux fuel rest
      | none => match findBlockLen? ds with
        | some len => match hb : pairBlock? (ds.take len) with
          | some out => .block (ds.take len) out hb :: pairChunksAux fuel (ds.drop len)
          | none => .single d1 :: pairChunksAux fuel (d2 :: d3 :: rest)
        | none => .single d1 :: pairChunksAux fuel (d2 :: d3 :: rest)

/-- Decompose `ds` into chunks tracking exact alignment with `pairDirs ds`. -/
def pairChunks : List Directive → List PairChunk | [] => [] | ds => pairChunksAux ds.length ds

end LeanQbe.T.Arm64
end

namespace LeanQbe.T.Arm64

private theorem opt_none_ne_some {α : Type} {P : Prop} {x : α} (h : (none : Option α) = some x) :
    P := nomatch h

private theorem bool_false_ne_true {P : Prop} (h : false = true) : P := nomatch h

private theorem ite_some_eq {α : Type} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y :=
  if hp : P then ⟨hp, Option.some.inj (by rwa [ite_eq_left hp] at h)⟩
  else opt_none_ne_some (by rwa [ite_eq_right hp] at h)

private theorem ite_opt_eq_some {α : Type} {P : Prop} [Decidable P] {o : Option α} {y : α}
    (h : (if P then o else none) = some y) : P ∧ o = some y :=
  if hp : P then ⟨hp, by rwa [ite_eq_left hp] at h⟩
  else opt_none_ne_some (by rwa [ite_eq_right hp] at h)

private theorem ite_elim_eq {α : Type} {P : Prop} [Decidable P] {a b y : α}
    (h : (if P then a else b) = y) : (P ∧ a = y) ∨ (¬P ∧ b = y) :=
  if hp : P then .inl ⟨hp, by rwa [ite_eq_left hp] at h⟩
  else .inr ⟨hp, by rwa [ite_eq_right hp] at h⟩

private theorem flatMap_single (f : PairChunk → List Directive) (hf : ∀ d, f (.single d) = [d])
    (ds : List Directive) : (ds.map PairChunk.single).flatMap f = ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    change f (.single d) ++ (rest.map PairChunk.single).flatMap f = d :: rest; rw [hf d, ih]; rfl

private theorem pairChunksAux_orig (fuel : Nat) (ds : List Directive) :
    (pairChunksAux fuel ds).flatMap PairChunk.orig = ds := by
  induction fuel generalizing ds with
  | zero => exact flatMap_single PairChunk.orig (fun _ => rfl) ds
  | succ f ih => match ds with
    | [] | [_] => rfl
    | [d1, d2] =>
      dsimp only [pairChunksAux]; split <;> simp only [List.flatMap_cons, List.flatMap_nil] <;> rfl
    | d1 :: d2 :: d3 :: rest =>
      dsimp only [pairChunksAux]
      repeat' (first | split | (rw [List.flatMap_cons]; dsimp only [PairChunk.orig]))
      all_goals simp only [List.cons_append, List.nil_append, ih, List.take_append_drop]

private theorem pairChunksAux_paired (fuel : Nat) (ds : List Directive) :
    (pairChunksAux fuel ds).flatMap PairChunk.out = pairDirsAux fuel ds := by
  induction fuel generalizing ds with
  | zero => exact flatMap_single PairChunk.out (fun _ => rfl) ds
  | succ f ih => match ds with
    | [] | [_] => rfl
    | [d1, d2] =>
      dsimp only [pairChunksAux, pairDirsAux]; split <;> rename_i hs <;>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] <;>
        dsimp only [PairChunk.out] <;> rw [hs] <;> rfl
    | d1 :: d2 :: d3 :: rest =>
      dsimp only [pairChunksAux, pairDirsAux]
      repeat' (first | split | (rw [List.flatMap_cons]; dsimp only [PairChunk.out]))
      all_goals simp_all only [List.cons_append, List.nil_append, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq]

public theorem pairChunks_orig (ds : List Directive) :
    (pairChunks ds).flatMap PairChunk.orig = ds := by
  cases ds with | nil => rfl | cons _ _ => exact pairChunksAux_orig _ _

public theorem pairChunks_paired (ds : List Directive) :
    (pairChunks ds).flatMap PairChunk.out = pairDirs ds := by
  cases ds with | nil => rfl | cons _ _ => exact pairChunksAux_paired _ _

/-- True iff `d` can be a memory operand (`d1`/`d2` of `pairStep?`, `d1`/`d3` of `pairStep3?` or
`d2` after an `ADD` in `pairStep3Add?`, or the final directive of `pairBlock?`) or the elided
`ORR wd, wzr, wd` second operand of `selfOrrStep?`. -/
@[expose] public def isPairMemDir : Directive → Bool
  | .instr ⟨_, .STR _ _⟩ | .instr ⟨_, .LDR _ (.addr _)⟩ => true
  | d => isSelfMov32 d || isSelfUbfm64 d

/-- True iff `d` can appear inside a multi-directive pairing chunk (never a label, NOP,
branch, call, return, or PC-relative op). -/
@[expose] public def isPairMidDir : Directive → Bool
  | .instr ⟨_, .ADD_e ..⟩ | .instr ⟨_, .SUB_e ..⟩ | .instr ⟨_, .ADDS_e ..⟩
  | .instr ⟨_, .SUBS_e ..⟩ | .instr ⟨_, .ADD_s ..⟩ | .instr ⟨_, .SUB_s ..⟩
  | .instr ⟨_, .ADDS_s ..⟩ | .instr ⟨_, .SUBS_s ..⟩ | .instr ⟨_, .AND_i ..⟩
  | .instr ⟨_, .ORR_i ..⟩ | .instr ⟨_, .EOR_i ..⟩ | .instr ⟨_, .ANDS_i ..⟩
  | .instr ⟨_, .AND_s ..⟩ | .instr ⟨_, .ORR_s ..⟩ | .instr ⟨_, .ORN_s ..⟩
  | .instr ⟨_, .EOR_s ..⟩ | .instr ⟨_, .BIC_s ..⟩ | .instr ⟨_, .EON_s ..⟩
  | .instr ⟨_, .ANDS_s ..⟩ | .instr ⟨_, .BICS_s ..⟩ | .instr ⟨_, .MOVZ ..⟩
  | .instr ⟨_, .MOVK ..⟩ | .instr ⟨_, .MOVN ..⟩ | .instr ⟨_, .UBFM ..⟩
  | .instr ⟨_, .SBFM ..⟩ | .instr ⟨_, .EXTR ..⟩ | .instr ⟨_, .CLZ ..⟩
  | .instr ⟨_, .CLS ..⟩ | .instr ⟨_, .RBIT ..⟩ | .instr ⟨_, .REV ..⟩
  | .instr ⟨_, .REV16 ..⟩ | .instr ⟨_, .REV32 ..⟩ | .instr ⟨_, .LSLV ..⟩
  | .instr ⟨_, .LSRV ..⟩ | .instr ⟨_, .ASRV ..⟩ | .instr ⟨_, .RORV ..⟩
  | .instr ⟨_, .MADD ..⟩ | .instr ⟨_, .MSUB ..⟩ | .instr ⟨_, .SMADDL ..⟩
  | .instr ⟨_, .UMADDL ..⟩ | .instr ⟨_, .SMSUBL ..⟩ | .instr ⟨_, .UMSUBL ..⟩
  | .instr ⟨_, .SMULH ..⟩ | .instr ⟨_, .UMULH ..⟩ | .instr ⟨_, .SDIV ..⟩
  | .instr ⟨_, .UDIV ..⟩ | .instr ⟨_, .ADC ..⟩ | .instr ⟨_, .ADCS ..⟩
  | .instr ⟨_, .SBC ..⟩ | .instr ⟨_, .SBCS ..⟩ | .instr ⟨_, .CSEL ..⟩
  | .instr ⟨_, .CSINC ..⟩ | .instr ⟨_, .CSINV ..⟩ | .instr ⟨_, .CSNEG ..⟩
  | .instr ⟨_, .CCMP_reg ..⟩ | .instr ⟨_, .CCMP_imm ..⟩ | .instr ⟨_, .CCMN_reg ..⟩
  | .instr ⟨_, .CCMN_imm ..⟩ | .instr ⟨_, .LDP ..⟩ | .instr ⟨_, .STP ..⟩
  | .instr ⟨_, .LDRB ..⟩ | .instr ⟨_, .LDRSB ..⟩ | .instr ⟨_, .LDRH ..⟩
  | .instr ⟨_, .LDRSH ..⟩ | .instr ⟨_, .LDRSW ..⟩ | .instr ⟨_, .LDR _ (.lit (.pool _))⟩
  | .instr ⟨_, .STR ..⟩ | .instr ⟨_, .LDR _ (.addr _)⟩ => true
  | _ => false

private theorem mkUnindexedImm_of_unindexedImm {a : AddrExpr} {b : RegOrSp .W64} {o : Int64}
    (h : unindexedImm? a = some (b, o)) : a = mkUnindexedImm b o := by
  rcases a with ⟨base, off⟩; cases off with
  | reg _ => exact opt_none_ne_some h
  | imm ia =>
    rcases ia with ⟨imm, idx⟩; cases imm <;> cases idx <;>
      first
        | exact opt_none_ne_some h
        | (rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩; rfl)

public theorem mkIndexedAddr_of_indexedAddr {a : AddrExpr} {rb ri : XReg} {zext : Bool}
    {amt : MemExtendAmount} (h : indexedAddr? a = some (rb, ri, zext, amt)) :
    a = mkIndexedAddr rb ri zext amt := by
  rcases a with ⟨⟨b⟩, off⟩; cases b with
  | SP => exact opt_none_ne_some h
  | reg _ =>
    cases off with
    | imm _ => exact opt_none_ne_some h
    | reg mr =>
      rcases mr with ⟨⟨w, ⟨xr⟩⟩, ⟨ty, a'⟩⟩
      cases w <;> cases xr <;> cases ty <;>
        first | exact opt_none_ne_some h | (cases Option.some.inj h; rfl)

private theorem unindexed_map_some {α : Type} {f : RegOrSp .W64 → Int64 → α} {a : AddrExpr} {x : α}
    (h : (match unindexedImm? a with | some (b, o) => some (f b o) | none => none) = some x) :
    ∃ b o, a = mkUnindexedImm b o ∧ f b o = x := by
  cases hi : unindexedImm? a with
  | none => rw [hi] at h; exact opt_none_ne_some h
  | some p =>
    rcases p with ⟨b, o⟩; rw [hi] at h
    exact ⟨b, o, mkUnindexedImm_of_unindexedImm hi, Option.some.inj h⟩

public theorem pairCand_toDir {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    d = c.toDir := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | STR s a => obtain ⟨b, o, rfl, rfl⟩ := unindexed_map_some h; rfl
    | LDR r src =>
      cases src with
      | lit _ => exact opt_none_ne_some h
      | addr a => obtain ⟨b, o, rfl, rfl⟩ := unindexed_map_some h; rfl
    | _ => exact opt_none_ne_some h
  | _ => exact opt_none_ne_some h

private theorem pairCand_props {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true ∧ isPairMemDir d = true := by
  rw [pairCand_toDir h]; cases c <;> exact ⟨⟨_, rfl⟩, rfl, rfl⟩

public theorem pairCand_isPairMemDir {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    isPairMemDir d = true := (pairCand_props h).2.2

private theorem pairStoreAux_isInstr {w : RegWidth} {s1 s2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairStoreAux? w s1 b1 o1 s2 b2 o2 = some dp) : ∃ ip, dp = .instr ip := by
  delta pairStoreAux? at h; obtain ⟨_, hm⟩ := ite_opt_eq_some h
  cases ho : pairOffsets? w o1 o2 with
  | none => rw [ho] at hm; exact opt_none_ne_some hm
  | some p => rcases p with ⟨_, _⟩; rw [ho] at hm; exact ⟨_, (Option.some.inj hm).symm⟩

private theorem pairLoadAux_isInstr {w : RegWidth} {r1 r2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairLoadAux? w r1 b1 o1 r2 b2 o2 = some dp) : ∃ ip, dp = .instr ip := by
  delta pairLoadAux? at h; obtain ⟨_, hm⟩ := ite_opt_eq_some h
  cases ho : pairOffsets? w o1 o2 with
  | none => rw [ho] at hm; exact opt_none_ne_some hm
  | some p => rcases p with ⟨_, _⟩; rw [ho] at hm; exact ⟨_, (Option.some.inj hm).symm⟩

private theorem mkSelfMov32_isPairMemDir (d : XReg) : isPairMemDir (mkSelfMov32 d) = true := by
  change (isSelfMov32 (mkSelfMov32 d) || isSelfUbfm64 (mkSelfMov32 d)) = true
  rw [show isSelfMov32 (mkSelfMov32 d) = true from decide_eq_true ⟨rfl, rfl⟩]; rfl

private theorem mkSelfUbfm64_isPairMemDir (d : XReg) {imms : Nat} (hle : imms ≤ 63) :
    isPairMemDir (mkSelfUbfm64 d imms) = true := by
  change (isSelfMov32 (mkSelfUbfm64 d imms) || isSelfUbfm64 (mkSelfUbfm64 d imms)) = true
  rw [show isSelfUbfm64 (mkSelfUbfm64 d imms) = true from decide_eq_true ⟨rfl, hle⟩, Bool.or_true]

public theorem isSelfMov32Reg_props {d : XReg} {dir : Directive} (h : isSelfMov32Reg d dir = true) :
    dir = mkSelfMov32 d ∧ (∃ i, dir = .instr i) ∧ isPairMemDir dir = true := by
  cases dir with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @ORR_s w dst rn sr =>
      cases w with | W64 => exact bool_false_ne_true h | W32 =>
      rcases dst with ⟨rd⟩; rcases rn with ⟨rn0⟩; rcases sr with ⟨⟨rs⟩, amt, shft⟩
      cases rd <;> cases rn0 <;> cases rs <;> cases shft <;>
        first | exact bool_false_ne_true h |
          (rcases of_decide_eq_true h with ⟨rfl, rfl, rfl⟩
           exact ⟨rfl, ⟨_, rfl⟩, mkSelfMov32_isPairMemDir _⟩)
    | _ => first | exact bool_false_ne_true h | (cases ‹RegWidth› <;> exact bool_false_ne_true h)
  | _ => exact bool_false_ne_true h

public theorem selfUbfm64Imms_props {d : XReg} {dir : Directive} {imms : Nat}
    (h : selfUbfm64Imms? d dir = some imms) :
    dir = mkSelfUbfm64 d imms ∧ imms ≤ 63 ∧ (∃ i, dir = .instr i) ∧
    isPairMemDir dir = true := by
  cases dir with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @UBFM w dst rn immr imms0 =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases rn with ⟨rn0⟩; cases rd <;> cases rn0 <;> cases immr <;>
        first | exact opt_none_ne_some h |
          (rcases ite_some_eq h with ⟨⟨rfl, rfl, hle⟩, rfl⟩
           exact ⟨rfl, hle, ⟨_, rfl⟩, mkSelfUbfm64_isPairMemDir _ hle⟩)
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)
  | _ => exact opt_none_ne_some h

/-- Structural characterization of `selfOrrStep? d1 d2 = some dp`. -/
public inductive SelfOrrSpec : Directive → Directive → Directive → Prop where
  | and_mov32 (d : XReg) (rn : RegOrZr .W64) (imm : Int64)
      (h0 : 0 ≤ imm.toInt) (hlt : imm.toInt < 2 ^ 32) :
      SelfOrrSpec (.instr ⟨.W64, .AND_i (.low (.reg d) .W64) rn (.int64 imm)⟩)
        (mkSelfMov32 d) (.instr ⟨.W64, .AND_i (.low (.reg d) .W64) rn (.int64 imm)⟩)
  | ubfm_extract_mov32 (d : XReg) (rn : RegOrZr .W64) (immr imms : Nat)
      (hle : immr ≤ imms) (h63 : imms ≤ 63) (h32 : imms < immr + 32) :
      SelfOrrSpec (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr imms⟩)
        (mkSelfMov32 d) (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr imms⟩)
  | ubfm_lsl_mov32 (d : XReg) (rn : RegOrZr .W64) (immr imms : Nat)
      (h33 : 33 ≤ immr) (h63 : immr ≤ 63) (h1 : imms + 1 = immr) :
      SelfOrrSpec (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn immr imms⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .UBFM (.low (.reg d) .W32) (regOrZr32 rn) (immr - 32) (imms - 32)⟩)
  | csinc_mov32 (d : XReg) (rn rm : RegOrZr .W64) (cc : CondCode) :
      SelfOrrSpec (.instr ⟨.W64, .CSINC (.low (.reg d) .W64) rn rm cc⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .CSINC (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
  | cset_ubfm (d : XReg) (cc : CondCode) (imms : Nat) (h63 : imms ≤ 63) :
      SelfOrrSpec (.instr ⟨.W64, .CSINC (.low (.reg d) .W64) (.low .XZR .W64) (.low .XZR .W64) cc⟩)
        (mkSelfUbfm64 d imms)
        (.instr ⟨.W64, .CSINC (.low (.reg d) .W64) (.low .XZR .W64) (.low .XZR .W64) cc⟩)
  | csel_mov32 (d : XReg) (rn rm : RegOrZr .W64) (cc : CondCode) :
      SelfOrrSpec (.instr ⟨.W64, .CSEL (.low (.reg d) .W64) rn rm cc⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .CSEL (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
  | csinv_mov32 (d : XReg) (rn rm : RegOrZr .W64) (cc : CondCode) :
      SelfOrrSpec (.instr ⟨.W64, .CSINV (.low (.reg d) .W64) rn rm cc⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .CSINV (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
  | csneg_mov32 (d : XReg) (rn rm : RegOrZr .W64) (cc : CondCode) :
      SelfOrrSpec (.instr ⟨.W64, .CSNEG (.low (.reg d) .W64) rn rm cc⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .CSNEG (.low (.reg d) .W32) (regOrZr32 rn) (regOrZr32 rm) cc⟩)
  | orr_mov32 (d : XReg) (rn : RegOrZr .W64) :
      SelfOrrSpec (.instr ⟨.W64, .ORR_s (.low (.reg d) .W64) (.low .XZR .W64)
        { reg := rn, amount := 0, shift := .LSL }⟩) (mkSelfMov32 d)
        (.instr ⟨.W32, .ORR_s (.low (.reg d) .W32) (.low .XZR .W32)
          { reg := regOrZr32 rn, amount := 0, shift := .LSL }⟩)
  | orr_ubfm (d : XReg) (rn : RegOrZr .W64) (imms : Nat) (h63 : imms ≤ 63) :
      SelfOrrSpec (.instr ⟨.W64, .ORR_s (.low (.reg d) .W64) (.low .XZR .W64)
        { reg := rn, amount := 0, shift := .LSL }⟩) (mkSelfUbfm64 d imms)
        (.instr ⟨.W64, .UBFM (.low (.reg d) .W64) rn 0 imms⟩)
  | movz_mov32 (d : XReg) (imm : Int64) (h0 : 0 ≤ imm.toInt) (h65k : imm.toInt < 65536) :
      SelfOrrSpec (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
        (mkSelfMov32 d) (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
  | movz_ubfm (d : XReg) (imm : Int64) (imms : Nat) (h0 : 0 ≤ imm.toInt) (h65k : imm.toInt < 65536)
      (h63 : imms ≤ 63) (hlt : imm.toInt < 2 ^ (imms + 1)) :
      SelfOrrSpec (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
        (mkSelfUbfm64 d imms) (.instr ⟨.W64, .MOVZ (.low (.reg d) .W64) (.int64 imm) .LSL0⟩)
  | ldrb_ubfm (d : XReg) (a : AddrExpr) (imms : Nat)
      (ha : isPureUnindexedAddr a = true) (h63 : imms ≤ 63) (h7 : 7 ≤ imms) :
      SelfOrrSpec (.instr ⟨.W32, .LDRB (.low (.reg d) .W32) a⟩)
        (mkSelfUbfm64 d imms) (.instr ⟨.W32, .LDRB (.low (.reg d) .W32) a⟩)
  | ldrh_ubfm (d : XReg) (a : AddrExpr) (imms : Nat)
      (ha : isPureUnindexedAddr a = true) (h63 : imms ≤ 63) (h15 : 15 ≤ imms) :
      SelfOrrSpec (.instr ⟨.W32, .LDRH (.low (.reg d) .W32) a⟩)
        (mkSelfUbfm64 d imms) (.instr ⟨.W32, .LDRH (.low (.reg d) .W32) a⟩)

public theorem selfOrrStep_spec {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp) :
    SelfOrrSpec d1 d2 dp := by
  cases d1 with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | LDRB dst a =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨ha, h'⟩ := ite_opt_eq_some h
      cases hu : selfUbfm64Imms? d d2 with
      | none => rw [hu] at h'; exact opt_none_ne_some h'
      | some imms =>
        rw [hu] at h'; obtain ⟨h7, rfl⟩ := ite_some_eq h'
        obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu; exact .ldrb_ubfm d a imms ha h63 h7
    | LDRH dst a =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨ha, h'⟩ := ite_opt_eq_some h
      cases hu : selfUbfm64Imms? d d2 with
      | none => rw [hu] at h'; exact opt_none_ne_some h'
      | some imms =>
        rw [hu] at h'; obtain ⟨h15, rfl⟩ := ite_some_eq h'
        obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu; exact .ldrh_ubfm d a imms ha h63 h15
    | @AND_i w dst rn ce =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd <;> cases ce <;>
        first
          | exact opt_none_ne_some h
          | (rename_i d imm; rcases ite_some_eq h with ⟨⟨h0, hlt, hm⟩, rfl⟩
             rw [(isSelfMov32Reg_props hm).1]; exact .and_mov32 d rn imm h0 hlt)
    | @UBFM w dst rn immr imms =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      rcases ite_elim_eq h with ⟨⟨hle, h63, h32, hm⟩, h⟩ | ⟨_, h⟩
      · cases Option.some.inj h; rw [(isSelfMov32Reg_props hm).1]
        exact .ubfm_extract_mov32 d rn immr imms hle h63 h32
      · rcases ite_some_eq h with ⟨⟨h33, h63, h1, hm⟩, rfl⟩
        rw [(isSelfMov32Reg_props hm).1]; exact .ubfm_lsl_mov32 d rn immr imms h33 h63 h1
    | @CSINC w dst rn rm cc =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      rcases ite_elim_eq h with ⟨hm, h⟩ | ⟨_, h⟩
      · cases Option.some.inj h; rw [(isSelfMov32Reg_props hm).1]; exact .csinc_mov32 d rn rm cc
      · rcases ite_some_eq h with ⟨⟨rfl, rfl, hus⟩, rfl⟩
        obtain ⟨imms, hu⟩ := Option.isSome_iff_exists.mp hus
        obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu; exact .cset_ubfm d cc imms h63
    | @CSEL w dst rn rm cc =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨hm, rfl⟩ := ite_some_eq h; rw [(isSelfMov32Reg_props hm).1]
      exact .csel_mov32 d rn rm cc
    | @CSINV w dst rn rm cc =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨hm, rfl⟩ := ite_some_eq h; rw [(isSelfMov32Reg_props hm).1]
      exact .csinv_mov32 d rn rm cc
    | @CSNEG w dst rn rm cc =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd with | XZR => exact opt_none_ne_some h | reg d =>
      obtain ⟨hm, rfl⟩ := ite_some_eq h; rw [(isSelfMov32Reg_props hm).1]
      exact .csneg_mov32 d rn rm cc
    | @ORR_s w dst rn sr =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases rn with ⟨rn0⟩; rcases sr with ⟨srR, amt, sh⟩
      cases rd <;> cases rn0 <;> cases sh <;>
        first
          | exact opt_none_ne_some h
          | (rename_i d; obtain ⟨rfl, h'⟩ := ite_opt_eq_some h
             rcases ite_elim_eq h' with ⟨hm, h'⟩ | ⟨_, h'⟩
             · cases Option.some.inj h'; rw [(isSelfMov32Reg_props hm).1]; exact .orr_mov32 d srR
             · cases hu : selfUbfm64Imms? d d2 with
               | none => rw [hu] at h'; exact opt_none_ne_some h'
               | some imms =>
                 rw [hu] at h'; cases Option.some.inj h'
                 obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu; exact .orr_ubfm d srR imms h63)
    | @MOVZ w dst ce sh =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; cases rd <;> cases ce <;> cases sh <;>
        first
          | exact opt_none_ne_some h
          | (rename_i d imm; obtain ⟨⟨h0, h65k⟩, h'⟩ := ite_opt_eq_some h
             rcases ite_elim_eq h' with ⟨hm, h'⟩ | ⟨_, h'⟩
             · cases Option.some.inj h'; rw [(isSelfMov32Reg_props hm).1]
               exact .movz_mov32 d imm h0 h65k
             · cases hu : selfUbfm64Imms? d d2 with
               | none => rw [hu] at h'; exact opt_none_ne_some h'
               | some imms =>
                 rw [hu] at h'; obtain ⟨hlt, rfl⟩ := ite_some_eq h'
                 obtain ⟨rfl, h63, _, _⟩ := selfUbfm64Imms_props hu
                 exact .movz_ubfm d imm imms h0 h65k h63 hlt)
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)
  | _ => exact opt_none_ne_some h

public theorem selfOrrStep_props {d1 d2 dp : Directive} (h : selfOrrStep? d1 d2 = some dp) :
    (∃ ip, dp = .instr ip) ∧ (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧
    isPairMidDir d1 = true ∧ isPairMemDir d2 = true := by
  cases selfOrrStep_spec h with
  | and_mov32 d | ubfm_extract_mov32 d | ubfm_lsl_mov32 d | csinc_mov32 d
  | csel_mov32 d | csinv_mov32 d | csneg_mov32 d | orr_mov32 d | movz_mov32 d =>
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, mkSelfMov32_isPairMemDir d⟩
  | cset_ubfm d _ _ h63 | orr_ubfm d _ _ h63 | movz_ubfm d _ _ _ _ h63
  | ldrb_ubfm d _ _ _ h63 | ldrh_ubfm d _ _ _ h63 =>
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, mkSelfUbfm64_isPairMemDir d h63⟩

public theorem pairStep_isInstr {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ ip, dp = .instr ip) := by
  have fb : selfOrrStep? d1 d2 = some dp →
      (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ ip, dp = .instr ip) := fun hs =>
    let ⟨hip, hi1, hi2, _, _⟩ := selfOrrStep_props hs; ⟨hi1, hi2, hip⟩
  delta pairStep? at h
  cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact fb h | some c1 =>
  rw [hc1] at h
  cases hc2 : pairCand? d2 with
  | none => rw [hc2] at h; cases c1 with | store w1 | load w1 => cases w1 <;> exact fb h
  | some c2 =>
    rw [hc2] at h
    cases c1 <;> cases c2 <;> rename_i w1 _ _ _ w2 _ _ _ <;> cases w1 <;> cases w2 <;>
      first
        | exact ⟨(pairCand_props hc1).1, (pairCand_props hc2).1, pairStoreAux_isInstr h⟩
        | exact ⟨(pairCand_props hc1).1, (pairCand_props hc2).1, pairLoadAux_isInstr h⟩
        | exact fb h

public theorem pairStep_isPairMemDir {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) :
    (isPairMemDir d1 = true ∨ isPairMidDir d1 = true) ∧ isPairMemDir d2 = true := by
  have fb : selfOrrStep? d1 d2 = some dp →
      (isPairMemDir d1 = true ∨ isPairMidDir d1 = true) ∧ isPairMemDir d2 = true := fun hs =>
    let ⟨_, _, _, hmid1, hm2⟩ := selfOrrStep_props hs; ⟨.inr hmid1, hm2⟩
  delta pairStep? at h
  cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact fb h | some c1 =>
  rw [hc1] at h
  cases hc2 : pairCand? d2 with
  | none => rw [hc2] at h; cases c1 with | store w1 | load w1 => cases w1 <;> exact fb h
  | some c2 => exact ⟨.inl (pairCand_isPairMemDir hc1), pairCand_isPairMemDir hc2⟩

private theorem pairAux_map_isInstr {x : Option Directive} {d2 dp1 dp2 : Directive}
    (h : x.map (d2, ·) = some (dp1, dp2)) (hi : ∀ dp, x = some dp → ∃ ip, dp = .instr ip) :
    dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
  rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨rfl, hi q hq⟩

private theorem mkAddIdxX16_props (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) :
    (∃ i, mkAddIdxX16 rb ri zext amt = .instr i) ∧
    isPairMidDir (mkAddIdxX16 rb ri zext amt) = true := by cases zext <;> exact ⟨⟨_, rfl⟩, rfl⟩

private theorem movImmDst_props {d : Directive} {r : XReg} (h : movImmDst? d = some r) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @MOVZ w dst ce _ | @MOVN w dst ce _ =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩
      cases rd <;> cases ce <;> first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
    | @ORR_i w dst rn ce =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
      rcases dst with ⟨rd⟩; rcases rn with ⟨rn0⟩; cases rd <;> cases rn0 <;> cases ce <;>
        first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)
  | _ => exact opt_none_ne_some h

private abbrev Step3Props (d1 d2 d3 dp1 dp2 : Directive) : Prop :=
  (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
  (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
  isPairMemDir d1 = true ∧ isPairMidDir d2 = true ∧ isPairMemDir d3 = true

private theorem pairStep3IdxAux_props {isStore : Bool} {w : RegWidth} {t1 : RegOrZr w}
    {a1 : AddrExpr} {d2 d3 dp1 dp2 : Directive}
    (h : pairStep3IdxAux? isStore w t1 a1 d2 d3 = some (dp1, dp2)) :
    (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    isPairMidDir d2 = true ∧ isPairMemDir d3 = true := by
  delta pairStep3IdxAux? at h
  cases hi : indexedAddr? a1 with | none => rw [hi] at h; exact opt_none_ne_some h | some p =>
  rcases p with ⟨rb, ri, zext, amt⟩; rw [hi] at h
  cases hc3 : pairCand? d3 with | none => rw [hc3] at h; exact opt_none_ne_some h | some c3 =>
  rw [hc3] at h; obtain ⟨hcond, h'⟩ := ite_opt_eq_some h
  have hmid := hcond.1 ▸ mkAddIdxX16_props rb ri zext amt; have hc3p := pairCand_props hc3
  have hdp : dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
    cases isStore <;> cases w <;> cases c3 <;> rename_i w3 _ _ _ <;> cases w3 <;>
      first
        | exact opt_none_ne_some h'
        | exact pairAux_map_isInstr (ite_opt_eq_some h').2 (fun _ => pairStoreAux_isInstr)
        | exact pairAux_map_isInstr (ite_opt_eq_some h').2 (fun _ => pairLoadAux_isInstr)
  rcases hdp with ⟨rfl, hip2⟩; exact ⟨hmid.1, hc3p.1, hmid.1, hip2, hmid.2, hc3p.2.2⟩

/-- Structural characterization of `pairStep3Idx? d1 d2 d3 = some (dp1, dp2)`. -/
public inductive PairStep3IdxSpec (d2 d3 dp1 dp2 : Directive) : Directive → Prop where
  | str (w : RegWidth) (t1 : RegOrZr w) (a1 : AddrExpr)
      (h : pairStep3IdxAux? true w t1 a1 d2 d3 = some (dp1, dp2)) :
      PairStep3IdxSpec d2 d3 dp1 dp2 (.instr ⟨w, .STR t1 a1⟩)
  | ldr (w : RegWidth) (t1 : RegOrZr w) (a1 : AddrExpr)
      (h : pairStep3IdxAux? false w t1 a1 d2 d3 = some (dp1, dp2)) :
      PairStep3IdxSpec d2 d3 dp1 dp2 (.instr ⟨w, .LDR t1 (.addr a1)⟩)

public theorem pairStep3Idx_spec {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Idx? d1 d2 d3 = some (dp1, dp2)) : PairStep3IdxSpec d2 d3 dp1 dp2 d1 := by
  cases d1 with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | STR t1 a1 => exact .str _ t1 a1 h
    | LDR t1 src =>
      cases src with | lit _ => exact opt_none_ne_some h | addr a1 => exact .ldr _ t1 a1 h
    | _ => exact opt_none_ne_some h
  | _ => exact opt_none_ne_some h

private theorem pairStep3Idx_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Idx? d1 d2 d3 = some (dp1, dp2)) : Step3Props d1 d2 d3 dp1 dp2 := by
  cases pairStep3Idx_spec h with
  | str _ _ _ ha | ldr _ _ _ ha =>
    obtain ⟨h2, h3, hp1, hp2, hm2, hm3⟩ := pairStep3IdxAux_props ha
    exact ⟨⟨_, rfl⟩, h2, h3, hp1, hp2, rfl, hm2, hm3⟩

private theorem pairStep3Mov_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Mov? d1 d2 d3 = some (dp1, dp2)) : Step3Props d1 d2 d3 dp1 dp2 := by
  delta pairStep3Mov? at h
  cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact opt_none_ne_some h | some c1 =>
  rw [hc1] at h; cases hm : movImmDst? d2 with
  | none =>
    rw [hm] at h
    cases c1 with
    | store w1 => cases w1 <;> exact opt_none_ne_some h
    | load => exact opt_none_ne_some h
  | some _ =>
    rw [hm] at h; cases hc3 : pairCand? d3 with
    | none =>
      rw [hc3] at h
      cases c1 with
      | store w1 => cases w1 <;> exact opt_none_ne_some h
      | load => exact opt_none_ne_some h
    | some c3 =>
      rw [hc3] at h; have p1 := pairCand_props hc1; have p3 := pairCand_props hc3
      obtain ⟨hi2, hmid⟩ := movImmDst_props hm
      have hdp : dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
        cases c1 <;> cases c3 <;> rename_i w1 _ _ _ w3 _ _ _ <;> cases w1 <;> cases w3 <;>
          first
            | exact opt_none_ne_some h
            | exact pairAux_map_isInstr (ite_opt_eq_some h).2 (fun _ => pairStoreAux_isInstr)
      rcases hdp with ⟨rfl, hip2⟩; exact ⟨p1.1, hi2, p3.1, hi2, hip2, p1.2.2, hmid, p3.2.2⟩

private theorem pairStep3Mem_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Mem? d1 d2 d3 = some (dp1, dp2)) : Step3Props d1 d2 d3 dp1 dp2 := by
  delta pairStep3Mem? at h
  cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact opt_none_ne_some h | some c1 =>
  rw [hc1] at h; cases hc2 : pairCand? d2 with
  | none =>
    rw [hc2] at h; cases c1 with | store w1 | load w1 => cases w1 <;> exact opt_none_ne_some h
  | some c2 =>
    rw [hc2] at h; cases hc3 : pairCand? d3 with
    | none =>
      rw [hc3] at h
      cases c1 <;> cases c2 <;> rename_i w1 _ _ _ _ _ _ _ <;> cases w1 <;> exact opt_none_ne_some h
    | some c3 =>
      rw [hc3] at h
      have p1 := pairCand_props hc1; have p2 := pairCand_props hc2; have p3 := pairCand_props hc3
      have hdp : dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
        cases c1 <;> cases c2 <;> cases c3 <;> rename_i w1 _ _ _ _ _ _ _ w3 _ _ _ <;>
          cases w1 <;> cases w3 <;>
          first
            | exact opt_none_ne_some h
            | exact pairAux_map_isInstr (ite_opt_eq_some h).2 (fun _ => pairStoreAux_isInstr)
            | exact pairAux_map_isInstr (ite_opt_eq_some h).2 (fun _ => pairLoadAux_isInstr)
      rcases hdp with ⟨rfl, hip2⟩; exact ⟨p1.1, p2.1, p3.1, p2.1, hip2, p1.2.2, p2.2.1, p3.2.2⟩

public theorem addImm64_eq {d : Directive} {rd rn : XReg} {imm : Int64}
    (h : addImm64? d = some (rd, rn, imm)) : d = mkAddImm64 rd rn imm := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | @ADD_e w dst src rhs =>
      cases w with | W32 => exact opt_none_ne_some h | W64 =>
        rcases dst with ⟨rd0⟩; rcases src with ⟨rn0⟩
        cases rd0 <;> cases rn0 <;> cases rhs <;> try exact opt_none_ne_some h
        rename_i im; rcases im with ⟨ce, sh⟩
        cases ce <;> cases sh <;> first | exact opt_none_ne_some h | (cases Option.some.inj h; rfl)
    | _ => first | exact opt_none_ne_some h | (cases ‹RegWidth› <;> exact opt_none_ne_some h)
  | _ => exact opt_none_ne_some h

private theorem pairStep3Add_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Add? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    isPairMidDir d1 = true ∧ isPairMemDir d2 = true ∧ isPairMidDir d2 = true ∧
    isPairMemDir d3 = true := by
  delta pairStep3Add? at h
  cases ha : addImm64? d1 with | none => rw [ha] at h; exact opt_none_ne_some h | some p =>
  rcases p with ⟨rd, rb, imm⟩; rw [ha] at h
  cases hc2 : pairCand? d2 with | none => rw [hc2] at h; exact opt_none_ne_some h | some c2 =>
  obtain ⟨hi2, hmid2, hmem2⟩ := pairCand_props hc2; rw [hc2] at h
  cases c2 <;>
    (obtain ⟨_, hmap⟩ := ite_opt_eq_some h
     obtain ⟨q, hq, heq⟩ := Option.map_eq_some_iff.mp hmap
     rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [addImm64_eq ha]
     exact ⟨⟨_, rfl⟩, hi2, (pairStep_isInstr hq).2.1, ⟨_, rfl⟩,
       (pairStep_isInstr hq).2.2, rfl, hmem2, hmid2, (pairStep_isPairMemDir hq).2⟩)

private theorem step3_lift {d1 d2 d3 dp1 dp2 : Directive} (p : Step3Props d1 d2 d3 dp1 dp2) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    (isPairMemDir d1 = true ∨ isPairMidDir d1 = true ∧ isPairMemDir d2 = true) ∧
    isPairMidDir d2 = true ∧ isPairMemDir d3 = true :=
  let ⟨a, b, c, d, e, f, g, i⟩ := p; ⟨a, b, c, d, e, .inl f, g, i⟩

public theorem pairStep3_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    (isPairMemDir d1 = true ∨ isPairMidDir d1 = true ∧ isPairMemDir d2 = true) ∧
    isPairMidDir d2 = true ∧ isPairMemDir d3 = true := by
  delta pairStep3? at h
  cases h1 : pairStep3Idx? d1 d2 d3 with
  | some _ => rw [h1] at h; cases Option.some.inj h; exact step3_lift (pairStep3Idx_props h1)
  | none =>
    rw [h1] at h
    cases h2 : pairStep3Mov? d1 d2 d3 with
    | some _ => rw [h2] at h; cases Option.some.inj h; exact step3_lift (pairStep3Mov_props h2)
    | none =>
      rw [h2] at h
      cases h3 : pairStep3Mem? d1 d2 d3 with
      | some _ => rw [h3] at h; cases Option.some.inj h; exact step3_lift (pairStep3Mem_props h3)
      | none =>
        rw [h3] at h; obtain ⟨a, b, c, d, e, f, g, i, j⟩ := pairStep3Add_props h
        exact ⟨a, b, c, d, e, .inr ⟨f, g⟩, i, j⟩

public theorem pairStep3_isInstr {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) := by
  obtain ⟨h1, h2, h3, hp1, hp2, _⟩ := pairStep3_props h; exact ⟨h1, h2, h3, hp1, hp2⟩

public theorem pairStep_not_label {d1 d2 dp : Directive}
    (h : pairStep? d1 d2 = some dp) (l : String) :
    d1 ≠ .label l ∧ d2 ≠ .label l ∧ dp ≠ .label l := by
  rcases pairStep_isInstr h with ⟨⟨_, hd1⟩, ⟨_, hd2⟩, ⟨_, hdp⟩⟩; rw [hd1, hd2, hdp]
  exact ⟨(fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e)⟩

public theorem pairStep3_not_label {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) (l : String) :
    d1 ≠ .label l ∧ d2 ≠ .label l ∧ d3 ≠ .label l ∧ dp1 ≠ .label l ∧ dp2 ≠ .label l := by
  rcases pairStep3_isInstr h with ⟨⟨_, hd1⟩, ⟨_, hd2⟩, ⟨_, hd3⟩, ⟨_, hp1⟩, ⟨_, hp2⟩⟩
  rw [hd1, hd2, hd3, hp1, hp2]
  exact ⟨(fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e),
    (fun e => nomatch e), (fun e => nomatch e)⟩

private theorem getLast_of_reverse_cons {α : Type} {l rev : List α} {x : α}
    (hr : l.reverse = x :: rev) (hne : l ≠ []) : l.getLast hne = x := by
  have h1 : l = rev.reverse ++ [x] := by simpa [List.reverse_cons] using congrArg List.reverse hr
  subst h1; simp

private theorem aluRW_props {d : Directive} {p : List XRegOrSp × Option XReg}
    (h : aluRW? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | LDR _ src =>
      cases src with
      | addr _ => exact opt_none_ne_some h
      | lit l => cases l with | addr _ => exact opt_none_ne_some h | pool _ => exact ⟨⟨_, rfl⟩, rfl⟩
    | _ => first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
  | _ => exact opt_none_ne_some h

private theorem pairMemPair_props {d : Directive} {p : PairMemPair}
    (h : pairMemPair? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op <;> first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
  | _ => exact opt_none_ne_some h

private theorem otherLoadRW_props {d : Directive} {p : List XRegOrSp × Option XReg}
    (h : otherLoadRW? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op with
    | LDR _ src | LDRSW _ src =>
      cases src with | lit _ => exact opt_none_ne_some h | addr _ => exact ⟨⟨_, rfl⟩, rfl⟩
    | _ => first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩
  | _ => exact opt_none_ne_some h

private theorem pureMid_of_cases {d : Directive}
    (h : aluRW? d = none → pairCand? d = none → pairMemPair? d = none →
      otherLoadRW? d = none → False) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases ha : aluRW? d with | some _ => exact aluRW_props ha | none =>
  cases hc : pairCand? d with | some _ => have p := pairCand_props hc; exact ⟨p.1, p.2.1⟩ | none =>
  cases hp : pairMemPair? d with | some _ => exact pairMemPair_props hp | none =>
  cases ho : otherLoadRW? d with | some _ => exact otherLoadRW_props ho | none =>
  exact False.elim (h ha hc hp ho)

private theorem dirCommutesWithCand_props {c : PairCand} {d : Directive}
    (h : dirCommutesWithCand c d = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc hp ho => by
    delta dirCommutesWithCand at h; rw [ha, hc, hp, ho] at h; cases c <;> exact bool_false_ne_true h

private theorem dirNoReadReg_props {d : Directive} {x : XReg}
    (h : dirNoReadReg d x = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc hp ho => by
    delta dirNoReadReg at h; rw [ha, hc, hp, ho] at h; exact bool_false_ne_true h

private theorem dirNoWriteReg_props {d : Directive} {x : XReg}
    (h : dirNoWriteReg d x = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc hp ho => by
    delta dirNoWriteReg at h; rw [ha, hc, hp, ho] at h; exact bool_false_ne_true h

private theorem dirKillsReg_props {d : Directive} {x : XReg}
    (h : dirKillsReg d x = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc _ ho => by
    delta dirKillsReg at h; rw [ha, hc, ho] at h; exact bool_false_ne_true h

private theorem addIdxExpr_props {d : Directive} {p : XReg × XReg × XReg × Bool × MemExtendAmount}
    (h : addIdxExpr? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩
    induction op <;>
      first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩ |
        (cases ‹RegWidth› <;> first | exact opt_none_ne_some h | exact ⟨⟨_, rfl⟩, rfl⟩)
  | _ => exact opt_none_ne_some h

private theorem validAnchorElem_props {xb : XReg} {anchor : Int64} {d : Directive}
    (h : validAnchorElem xb anchor d = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc _ _ => by
    delta validAnchorElem at h; rw [hc, ha] at h; exact bool_false_ne_true h

private theorem shiftAnchorDir_isInstr (ra xb : XReg) (anchor : Int64) {d : Directive}
    (hi : ∃ i, d = .instr i) : ∃ i, shiftAnchorDir ra xb anchor d = .instr i := by
  delta shiftAnchorDir
  cases pairCand? d with
  | none => exact hi
  | some c =>
    cases c with
    | store w src b o | load w src b o =>
      by_cases hb : (b == .low (.reg xb) .W64) = true
      · change ∃ i, (if (b == .low (.reg xb) .W64) = true then _ else d) = .instr i
        rw [ite_eq_left hb]; exact ⟨_, rfl⟩
      · change ∃ i, (if (b == .low (.reg xb) .W64) = true then _ else d) = .instr i
        rw [ite_eq_right hb]; exact hi

private theorem isPureMidElem_props {d : Directive} (h : isPureMidElem d = true) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc hp ho => by
    delta isPureMidElem at h; rw [ha, hc, hp, ho] at h; exact bool_false_ne_true h

private theorem pairGapSplit_props {orig : List Directive} {sink : Bool} {dp : Directive}
    {mid : List Directive} (h : pairGapSplit? orig = some (sink, dp, mid)) :
    (∃ i, dp = .instr i) ∧ (∀ d ∈ mid, (∃ i, d = .instr i) ∧ isPairMidDir d = true) := by
  rcases orig with _ | ⟨d1, tail⟩; · exact opt_none_ne_some h
  dsimp only [pairGapSplit?] at h; obtain ⟨_, h⟩ := ite_opt_eq_some h
  cases hrev : tail.reverse with
  | nil => rw [hrev] at h; exact opt_none_ne_some h
  | cons d2 midRev =>
    rw [hrev] at h; dsimp only at h
    cases hc1 : pairCand? d1 with | none => rw [hc1] at h; exact opt_none_ne_some h | some c1 =>
    rw [hc1] at h
    cases hc2 : pairCand? d2 with | none => rw [hc2] at h; exact opt_none_ne_some h | some c2 =>
    rw [hc2] at h
    cases hs : pairStep? d1 d2 with | none => rw [hs] at h; exact opt_none_ne_some h | some _ =>
    rw [hs] at h
    rcases ite_elim_eq h with ⟨h1, h⟩ | ⟨_, h⟩
    · rcases Prod.mk.inj (Option.some.inj h) with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨(pairStep_isInstr hs).2.2,
        fun d hd => dirCommutesWithCand_props (List.all_eq_true.mp h1 d hd)⟩
    · obtain ⟨h2, heq⟩ := ite_some_eq h
      rcases Prod.mk.inj heq with ⟨_, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      exact ⟨(pairStep_isInstr hs).2.2,
        fun d hd => dirCommutesWithCand_props (List.all_eq_true.mp h2 d hd)⟩

private theorem pairLocalAux_isInstr (fuel : Nat) (ds : List Directive)
    (hi : ∀ d ∈ ds, ∃ i, d = .instr i) : ∀ d ∈ pairLocalAux fuel ds, ∃ i, d = .instr i := by
  induction fuel generalizing ds with
  | zero => exact hi
  | succ fuel ih => match ds with
    | [] => intro _ h; exact False.elim (List.not_mem_nil h)
    | [d0] =>
      intro x hx; rcases List.mem_cons.mp hx with rfl | h0
      · exact hi _ List.mem_cons_self
      · exact False.elim (List.not_mem_nil h0)
    | d1 :: d2 :: rest =>
      have htail : ∀ d ∈ d1 :: pairLocalAux fuel (d2 :: rest), ∃ i, d = .instr i := fun d hd =>
        (List.mem_cons.mp hd).elim (· ▸ hi _ List.mem_cons_self)
          (ih (d2 :: rest) (fun x hx => hi x (List.mem_cons_of_mem _ hx)) d)
      dsimp only [pairLocalAux]; cases hs : pairStep? d1 d2 with
      | some dp =>
        dsimp only; intro d hd; rcases List.mem_cons.mp hd with rfl | hr
        · exact (pairStep_isInstr hs).2.2
        · exact ih rest (fun x hx => hi x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) d hr
      | none =>
        dsimp only; cases findGapLen? (d1 :: d2 :: rest) with | none => exact htail | some len =>
        dsimp only; by_cases hlen : 3 ≤ len ∧ len ≤ (d1 :: d2 :: rest).length
        · rw [ite_eq_left hlen]
          cases hg : pairGapSplit? ((d1 :: d2 :: rest).take len) with
          | none => exact htail
          | some p =>
            rcases p with ⟨sink, dp, mid⟩; have hgp := pairGapSplit_props hg
            have hdrop : ∀ x ∈ (d1 :: d2 :: rest).drop len, ∃ i, x = .instr i :=
              fun x hx => hi x (List.mem_of_mem_drop hx)
            cases sink <;> dsimp only <;> intro d hd
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with (hm1 | rfl) | hr
              · exact ih mid (fun x hx => (hgp.2 x hx).1) d hm1
              · exact hgp.1
              · exact ih _ hdrop d hr
            · rcases List.mem_cons.mp hd with rfl | hr
              · exact hgp.1
              · exact ih _ (fun x hx => (List.mem_append.mp hx).elim
                  (fun h1 => (hgp.2 x h1).1) (hdrop x)) d hr
        · rw [ite_eq_right hlen]; exact htail

private theorem pairLocal_isInstr (ds : List Directive) (hi : ∀ d ∈ ds, ∃ i, d = .instr i) :
    ∀ d ∈ pairLocal ds, ∃ i, d = .instr i := pairLocalAux_isInstr ds.length ds hi

private theorem pairLocal2_isInstr (ds : List Directive) (hi : ∀ d ∈ ds, ∃ i, d = .instr i) :
    ∀ d ∈ pairLocal2 ds, ∃ i, d = .instr i :=
  pairLocal_isInstr (pairLocal ds) (pairLocal_isInstr ds hi)

private abbrev BlockProps (orig out : List Directive) : Prop :=
  2 ≤ orig.length ∧ 1 ≤ out.length ∧
  (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
  (∀ d ∈ out, ∃ i, d = .instr i) ∧
  (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true)

private theorem pairWindow_props {orig out : List Directive} (h : pairWindow? orig = some out) :
    BlockProps orig out := by
  rcases orig with _ | ⟨d0, tail⟩; · exact opt_none_ne_some h
  dsimp only [pairWindow?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  cases hrev : (d0 :: tail).reverse with
  | nil =>
    have : ([] : List Directive).length = 0 := rfl
    rw [← hrev, List.length_reverse] at this; exact nomatch this
  | cons dLast initRev =>
    rw [hrev] at h; dsimp only at h; obtain ⟨hcond, h⟩ := ite_opt_eq_some h
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hcond
    rcases hcond with ⟨⟨_, ⟨cL, hcL⟩⟩, hall⟩; have hpL := pairCand_props hcL
    have horig : ∀ d ∈ d0 :: tail, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
      fun d hd => isPureMidElem_props (List.all_eq_true.mp hall d hd)
    obtain ⟨hsz, rfl⟩ := ite_some_eq h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
    refine ⟨by omega, hsz.1, horig, pairLocal2_isInstr _ (fun d hd => (horig d hd).1),
      fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩

private theorem pairDupAddIdx_props {orig out : List Directive}
    (h : pairDupAddIdx? orig = some out) : BlockProps orig out := by
  rcases orig with _ | ⟨dAdd1, rest⟩; · exact opt_none_ne_some h
  dsimp only [pairDupAddIdx?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  rcases hrev : rest.reverse with _ | ⟨dMem2, _ | ⟨dAdd2, _ | ⟨dMem1, preRev⟩⟩⟩ <;>
    try (rw [hrev] at h; exact opt_none_ne_some h)
  have hrest : rest = preRev.reverse ++ [dMem1, dAdd2, dMem2] := by
    simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse hrev
  rw [hrev] at h; dsimp only at h
  cases ha1 : addIdxExpr? dAdd1 with | none => rw [ha1] at h; exact opt_none_ne_some h | some p1 =>
  rcases p1 with ⟨rd1, rb1, ri1, z1, a1⟩; rw [ha1] at h
  cases ha2 : addIdxExpr? dAdd2 with | none => rw [ha2] at h; exact opt_none_ne_some h | some p2 =>
  rcases p2 with ⟨rd2, rb2, ri2, z2, a2⟩; rw [ha2] at h
  cases hc1 : pairCand? dMem1 with | none => rw [hc1] at h; exact opt_none_ne_some h | some c1 =>
  rw [hc1] at h
  cases hc2 : pairCand? dMem2 with | none => rw [hc2] at h; exact opt_none_ne_some h | some c2 =>
  rw [hc2] at h; obtain ⟨hcond, h⟩ := ite_opt_eq_some h
  have hpre : ∀ d ∈ preRev.reverse, (∃ i, d = .instr i) ∧ isPairMidDir d = true := fun d hd => by
    simp only [Bool.and_eq_true] at hcond
    have hm := List.all_eq_true.mp hcond.1.1.1.2 d hd
    simp only [Bool.and_eq_true] at hm; exact dirNoWriteReg_props hm.1.1
  have hpa1 := addIdxExpr_props ha1; have hpa2 := addIdxExpr_props ha2
  have hpc1 := pairCand_props hc1; have hpc2 := pairCand_props hc2
  have horig : ∀ d ∈ dAdd1 :: rest, (∃ i, d = .instr i) ∧ isPairMidDir d = true := fun d hd => by
    rw [hrest] at hd; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | hp | rfl | rfl | rfl <;>
      first | exact hpa1 | exact hpre d hp | exact ⟨hpc1.1, hpc1.2.1⟩ |
        exact hpa2 | exact ⟨hpc2.1, hpc2.2.1⟩
  have hlast : ∀ (hne : dAdd1 :: rest ≠ []),
      isPairMemDir ((dAdd1 :: rest).getLast hne) = true := fun hne => by
    have hr : (dAdd1 :: rest).reverse = dMem2 :: (dAdd2 :: dMem1 :: preRev ++ [dAdd1]) := by
      simp [List.reverse_cons, hrev]
    rw [getLast_of_reverse_cons hr hne]; exact hpc2.2.2
  have finish1 : ∀ {dp}, (∃ i, dp = .instr i) → out = dAdd1 :: (preRev.reverse ++ [dp]) →
      BlockProps (dAdd1 :: rest) out := fun {dp} hdp ho => by
    subst ho; refine ⟨by omega, by simp, horig, fun d hd => ?_, hlast⟩
    rcases List.mem_cons.mp hd with rfl | h1; · exact hpa1.1
    rcases List.mem_append.mp h1 with hp | h2; · exact (hpre d hp).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; subst h2; exact hdp
  have finish2 : ∀ {x y}, (∃ i, x = .instr i) → (∃ i, y = .instr i) →
      out = dAdd1 :: (preRev.reverse ++ [x, y]) → BlockProps (dAdd1 :: rest) out :=
    fun {x y} hx hy ho => by
      subst ho; refine ⟨by omega, by simp, horig, fun d hd => ?_, hlast⟩
      rcases List.mem_cons.mp hd with rfl | h1; · exact hpa1.1
      rcases List.mem_append.mp h1 with hp | h2; · exact (hpre d hp).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> assumption
  obtain ⟨_, h⟩ := ite_opt_eq_some h
  cases hps : pairStep? dMem1 (rebaseCandDir (.low (.reg rd1) .W64) c2) with
  | none => rw [hps] at h; exact opt_none_ne_some h
  | some dp =>
    rw [hps] at h; have hdp := (pairStep_isInstr hps).2.2
    have hmov : ∃ i, mkMov64 rd2 rd1 = .instr i := ⟨_, rfl⟩
    cases c1 with
    | store =>
      cases c2 with
      | load => exact opt_none_ne_some h
      | store =>
        rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
        · exact finish2 hdp hmov (Option.some.inj h).symm
        · exact finish2 hmov hdp (ite_some_eq h).2.symm
    | load =>
      cases c2 with
      | store => exact opt_none_ne_some h
      | load =>
        rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
        · exact finish1 hdp (Option.some.inj h).symm
        · rcases ite_elim_eq h with ⟨_, h⟩ | ⟨_, h⟩
          · exact finish2 hdp hmov (Option.some.inj h).symm
          · exact finish2 hmov hdp (ite_some_eq h).2.symm

public theorem splitClusterMid_append (xb : XReg) (anchor : Int64) (ds : List Directive) :
    (splitClusterMid xb anchor ds).1 ++ (splitClusterMid xb anchor ds).2 = ds ∧
    (∀ d ∈ (splitClusterMid xb anchor ds).1, validAnchorElem xb anchor d = true) := by
  dsimp only [splitClusterMid]
  have h1 : ∀ l acc, (∀ d ∈ acc, validAnchorElem xb anchor d = true) →
      let p := splitClusterMid.takeValid xb anchor l acc
      p.1 ++ p.2 = acc.reverse ++ l ∧ ∀ d ∈ p.1, validAnchorElem xb anchor d = true := fun l => by
    induction l with
    | nil =>
      intro acc ha; dsimp only [splitClusterMid.takeValid]
      exact ⟨rfl, fun d hd => ha d (List.mem_reverse.mp hd)⟩
    | cons d rest ih =>
      intro acc ha; dsimp only [splitClusterMid.takeValid]
      by_cases hvd : validAnchorElem xb anchor d = true
      · rw [ite_eq_left hvd]; simpa [List.reverse_cons, List.append_assoc] using ih (d :: acc)
          fun x hx => (List.mem_cons.mp hx).elim (· ▸ hvd) (ha x)
      · rw [ite_eq_right hvd]; exact ⟨rfl, fun x hx => ha x (List.mem_reverse.mp hx)⟩
  have htv := h1 ds [] (fun _ h => False.elim (List.not_mem_nil h))
  dsimp only at htv; simp only [List.reverse_nil, List.nil_append] at htv
  generalize splitClusterMid.takeValid xb anchor ds [] = tv at htv ⊢; rcases tv with ⟨cand, rest⟩
  have h2 : ∀ rev midAcc, (∀ d ∈ rev, validAnchorElem xb anchor d = true) →
      let q := splitClusterMid.trimRev rev midAcc
      q.1 ++ q.2 = rev.reverse ++ midAcc ∧ ∀ d ∈ q.1, validAnchorElem xb anchor d = true := by
    intro rev; induction rev with
    | nil =>
      intro midAcc _; dsimp only [splitClusterMid.trimRev]
      exact ⟨by rw [List.reverse_nil], fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons d revRest ih =>
      intro midAcc hrv; dsimp only [splitClusterMid.trimRev]
      by_cases hpc : (pairCand? d).isSome = true
      · rw [ite_eq_left hpc]
        exact ⟨by simp [List.reverse_cons], fun x hx => hrv x (List.mem_reverse.mp hx)⟩
      · rw [ite_eq_right hpc]; simpa [List.reverse_cons, List.append_assoc] using
          ih (d :: midAcc) (fun x hx => hrv x (List.mem_cons_of_mem _ hx))
  have htr := h2 cand.reverse [] (fun d hd => htv.2 d (List.mem_reverse.mp hd))
  dsimp only at htr; simp only [List.reverse_reverse, List.append_nil] at htr
  generalize splitClusterMid.trimRev cand.reverse [] = tr at htr ⊢; rcases tr with ⟨cl, trail⟩
  dsimp only at htv htr ⊢
  exact ⟨by rw [← List.append_assoc, htr.1, htv.1], htr.2⟩

private theorem validAnchorSelfElem_props {xb : XReg} {anchor : Int64} {d : Directive}
    (h : validAnchorSelfElem xb anchor d = true) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
  pureMid_of_cases fun ha hc _ _ => by
    delta validAnchorSelfElem at h; rw [hc, ha] at h; exact bool_false_ne_true h

private theorem shift_pairLocal2_isInstr (ra xb : XReg) (anchor : Int64) (ds : List Directive)
    (hi : ∀ d ∈ ds, (∃ i, d = .instr i) ∧ isPairMidDir d = true) :
    ∀ d ∈ pairLocal2 (ds.map (shiftAnchorDir ra xb anchor)), ∃ i, d = .instr i :=
  pairLocal2_isInstr _ fun _ hx =>
    let ⟨y, hy, heq⟩ := List.mem_map.mp hx; heq ▸ shiftAnchorDir_isInstr ra xb anchor (hi y hy).1

private theorem pairAnchorSelf_props {orig out : List Directive}
    (h : pairAnchorSelf? orig = some out) : BlockProps orig out := by
  rcases orig with _ | ⟨d0, tail⟩; · exact opt_none_ne_some h
  dsimp only [pairAnchorSelf?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  cases hrev : (d0 :: tail).reverse with
  | nil =>
    have : ([] : List Directive).length = 0 := rfl
    rw [← hrev, List.length_reverse] at this; exact nomatch this
  | cons dLast initRev =>
    have horig_eq : d0 :: tail = initRev.reverse ++ [dLast] := by
      simpa [List.reverse_cons] using congrArg List.reverse hrev
    rw [hrev] at h; dsimp only at h
    cases hc0 : oobCandBaseOff? d0 with
    | none => rw [hc0] at h; exact opt_none_ne_some h
    | some p0 =>
      rcases p0 with ⟨xb0, _⟩; rw [hc0] at h
      cases hcL : pairCand? dLast with
      | none => rw [hcL] at h; exact opt_none_ne_some h
      | some cL =>
        rw [hcL] at h
        cases cL with
        | store => exact opt_none_ne_some h
        | load wLast dst b oLast =>
          rcases dst with ⟨rL⟩; rcases b with ⟨xb1⟩
          cases rL <;> cases xb1 <;> try exact opt_none_ne_some h
          rename_i ra xb; obtain ⟨_, h⟩ := ite_opt_eq_some h
          cases ha : clusterAnchorOff? xb (d0 :: tail) with
          | none => rw [ha] at h; exact opt_none_ne_some h
          | some anchor =>
            rw [ha] at h; obtain ⟨hok, h⟩ := ite_opt_eq_some h
            simp only [Bool.and_eq_true] at hok; obtain ⟨_, rfl⟩ := ite_some_eq h
            have hpL := pairCand_props hcL
            have hinit : ∀ d ∈ initRev.reverse, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
              fun d hd => by
                have h2 := hok.2; dsimp only [pairAnchorSelfInitOk] at h2
                rcases ite_elim_eq h2 with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact validAnchorSelfElem_props (List.all_eq_true.mp h2 d hd)
                · have hm := List.all_eq_true.mp h2 d hd; simp only [Bool.and_eq_true] at hm
                  exact validAnchorElem_props hm.1
            have horig : ∀ d ∈ d0 :: tail, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
              fun d hd => by
                rw [horig_eq] at hd
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
                exact hd.elim (hinit d) (· ▸ ⟨hpL.1, hpL.2.1⟩)
            refine ⟨by omega, by simp, horig, fun d hd =>
              (List.mem_cons.mp hd).elim (· ▸ ⟨_, rfl⟩)
                (shift_pairLocal2_isInstr ra xb _ _ horig d),
              fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩

private theorem pairAnchorKilledAux_props {pref : List Directive} {killDir : Directive}
    {tail out : List Directive} (h : pairAnchorKilledAux? pref killDir tail = some out)
    (htail : ∀ d ∈ tail, ∃ i, d = .instr i) :
    (∀ d ∈ pref, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∃ i, killDir = .instr i) ∧ isPairMidDir killDir = true ∧
    1 ≤ out.length ∧ (∀ d ∈ out, ∃ i, d = .instr i) := by
  rcases pref with _ | ⟨d0, rest⟩; · exact opt_none_ne_some h
  dsimp only [pairAnchorKilledAux?] at h
  cases hoob : oobCandBaseOff? d0 with
  | none => rw [hoob] at h; exact opt_none_ne_some h
  | some p0 =>
    rcases p0 with ⟨xb, o0⟩; rw [hoob] at h; dsimp only at h
    cases ha : clusterAnchorOff? xb ((d0 :: rest).takeWhile fun d =>
        match pairCand? d with
        | some (.store _ _ b o) | some (.load _ _ b o) =>
          decide (b = .low (.reg xb) .W64) &&
          decide (o0.toInt - 252 ≤ o.toInt ∧ o.toInt ≤ o0.toInt + 504)
        | none => (aluRW? d).isSome) with
    | none => rw [ha] at h; exact opt_none_ne_some h
    | some anchor =>
      rw [ha] at h; dsimp only at h
      have hsp := splitClusterMid_append xb anchor (d0 :: rest)
      generalize splitClusterMid xb anchor (d0 :: rest) = cm at h hsp
      rcases cm with ⟨cl, mid⟩; dsimp only at h; obtain ⟨_, h⟩ := ite_opt_eq_some h
      cases hf : anchorKillCands.find? (fun ra =>
          ra != xb && dirKillsReg killDir ra && cl.all (dirNoTouchReg · ra) &&
          mid.all (dirNoReadReg · ra)) with
      | none => rw [hf] at h; exact opt_none_ne_some h
      | some ra =>
        rw [hf] at h; dsimp only at h
        have hpred := List.find?_some hf; simp only [Bool.and_eq_true] at hpred
        have hkill := dirKillsReg_props hpred.1.1.2
        have hmid : ∀ d ∈ mid, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
          fun d hd => dirNoReadReg_props (List.all_eq_true.mp hpred.2 d hd)
        have hcl : ∀ d ∈ cl, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
          fun d hd => validAnchorElem_props (hsp.2 d hd)
        have hpref : ∀ d ∈ d0 :: rest, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
          fun d hd => by rw [← hsp.1] at hd; exact (List.mem_append.mp hd).elim (hcl d) (hmid d)
        obtain ⟨_, rfl⟩ := ite_some_eq h
        refine ⟨hpref, hkill.1, hkill.2, by simp, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hr; · exact ⟨_, rfl⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with ((hp | hm) | rfl) | ht <;> first
          | exact shift_pairLocal2_isInstr ra xb anchor cl hcl d hp
          | exact (hmid d hm).1 | exact hkill.1 | exact htail d ht

private theorem pairAnchorKilled_props {orig out : List Directive}
    (h : pairAnchorKilled? orig = some out) : BlockProps orig out := by
  dsimp only [pairAnchorKilled?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  cases hrev : orig.reverse with
  | nil => rw [hrev] at h; exact opt_none_ne_some h
  | cons dLast pref1Rev =>
    have horig1 : orig = pref1Rev.reverse ++ [dLast] := by
      simpa [List.reverse_cons] using congrArg List.reverse hrev
    rw [hrev] at h; dsimp only at h; obtain ⟨hpc, h⟩ := ite_opt_eq_some h
    obtain ⟨cL, hcL⟩ := Option.isSome_iff_exists.mp hpc; have hpL := pairCand_props hcL
    have tail1 : ∀ {pr}, pairAnchorKilledAux? pr dLast [] = some out →
        (∀ x ∈ pr, (∃ i, x = .instr i) ∧ isPairMidDir x = true) ∧
          1 ≤ out.length ∧ ∀ d ∈ out, ∃ i, d = .instr i := fun ha =>
      let ⟨hpr, _, _, hlo, hout⟩ :=
        pairAnchorKilledAux_props ha (fun _ hx => False.elim (List.not_mem_nil hx))
      ⟨hpr, hlo, hout⟩
    cases pref1Rev with
    | nil =>
      dsimp only at h; obtain ⟨hpr, hlo, hout⟩ := tail1 h
      refine ⟨by omega, hlo, fun d hd => ?_, hout,
        fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩
      rw [horig1] at hd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
      exact hd.elim (hpr d) (· ▸ ⟨hpL.1, hpL.2.1⟩)
    | cons dKill pref2Rev =>
      dsimp only at h
      cases hprev : pairAnchorKilledAux? pref2Rev.reverse dKill [dLast] with
      | some _ =>
        rw [hprev] at h; dsimp only at h; cases Option.some.inj h
        obtain ⟨hpr, hki, hkm, hlo, hout⟩ := pairAnchorKilledAux_props hprev fun d hd => by
          rcases List.mem_cons.mp hd with rfl | h0; · exact hpL.1
          · exact False.elim (List.not_mem_nil h0)
        have horig2 : orig = pref2Rev.reverse ++ [dKill, dLast] := by
          simpa [List.reverse_cons, List.append_assoc] using horig1
        refine ⟨by omega, hlo, fun d hd => ?_, hout,
          fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩
        rw [horig2] at hd
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h2 | rfl | rfl <;>
          first | exact hpr d h2 | exact ⟨hki, hkm⟩ | exact ⟨hpL.1, hpL.2.1⟩
      | none =>
        rw [hprev] at h; dsimp only at h; obtain ⟨hpr, hlo, hout⟩ := tail1 h
        refine ⟨by omega, hlo, fun d hd => ?_, hout,
          fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩
        rw [horig1] at hd
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        exact hd.elim (hpr d) (· ▸ ⟨hpL.1, hpL.2.1⟩)

private theorem pairAnchorRev_props {orig out : List Directive}
    (h : pairAnchorRev? orig = some out) : BlockProps orig out := by
  rcases orig with _ | ⟨d0, tail⟩; · exact opt_none_ne_some h
  dsimp only [pairAnchorRev?] at h; obtain ⟨hlen, h⟩ := ite_opt_eq_some h
  cases hrev : (d0 :: tail).reverse with
  | nil =>
    have : ([] : List Directive).length = 0 := rfl
    rw [← hrev, List.length_reverse] at this; exact nomatch this
  | cons dLast _ =>
    rw [hrev] at h; dsimp only at h
    cases hbi : oobCandBaseOff? d0 with
    | none => rw [hbi] at h; exact opt_none_ne_some h
    | some p0 =>
      rcases p0 with ⟨xb, _⟩; rw [hbi] at h
      cases hcL : pairCand? dLast with | none => rw [hcL] at h; exact opt_none_ne_some h | some _ =>
      rw [hcL] at h; dsimp only at h
      cases ha : clusterAnchorOff? xb (d0 :: tail) with
      | none => rw [ha] at h; exact opt_none_ne_some h
      | some anchor =>
        rw [ha] at h; dsimp only at h
        obtain ⟨hall, h⟩ := ite_opt_eq_some h; obtain ⟨_, rfl⟩ := ite_some_eq h
        have hpL := pairCand_props hcL
        have horig : ∀ d ∈ d0 :: tail, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
          fun d hd => validAnchorSelfElem_props (List.all_eq_true.mp hall d hd)
        refine ⟨by omega, by simp, horig, fun d hd => ?_,
          fun hne => by rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2⟩
        rcases List.mem_cons.mp hd with rfl | hr; · exact ⟨_, rfl⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        exact hr.elim (shift_pairLocal2_isInstr xb xb _ _ horig d) (· ▸ ⟨_, rfl⟩)

private theorem ubfmReg_eq {d : Directive} {w : RegWidth} {rd rn : XReg} {immr imms : Nat}
    (h : ubfmReg? d = some (w, rd, rn, immr, imms)) :
    d = .instr ⟨w, .UBFM (.low (.reg rd) w) (.low (.reg rn) w) immr imms⟩ := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @UBFM w0 dst src immr0 imms0 =>
      rcases dst with ⟨rd0⟩; rcases src with ⟨rn0⟩
      cases rd0 <;> cases rn0 <;> first | exact opt_none_ne_some h | (cases Option.some.inj h; rfl)
    | _ => exact opt_none_ne_some h
  | _ => exact opt_none_ne_some h

private theorem addImmShiftReg_eq {d : Directive} {w : RegWidth} {rd rn : XReg}
    {imv : Int64} {sh : ImmShift}
    (h : addImmShiftReg? d = some (w, rd, rn, imv, sh)) :
    d = .instr ⟨w, .ADD_e (.low (.reg rd) w) (.low (.reg rn) w)
      (.imm { imm := .int64 imv, shift := sh })⟩ := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | @ADD_e w0 dst src rhs =>
      rcases dst with ⟨rd0⟩; rcases src with ⟨rn0⟩
      cases rd0 <;> cases rn0 <;> cases rhs <;> try exact opt_none_ne_some h
      rename_i im; rcases im with ⟨ce, sh0⟩
      cases ce <;> first | exact opt_none_ne_some h | (cases Option.some.inj h; rfl)
    | _ => exact opt_none_ne_some h
  | _ => exact opt_none_ne_some h

/-- Structural characterization of `pairDupUbfmAdd? orig = some out`. -/
public inductive DupUbfmAddSpec : List Directive → List Directive → Prop where
  | mk (w : RegWidth) (rd1 rn1 rd2 : XReg) (immr imms : Nat) (imv : Int64) (sh : ImmShift)
      (dMid d5 : Directive) (hne : rd1 ≠ rn1)
      (hmid1 : dirNoWriteReg dMid rd1 = true) (hmid2 : dirNoWriteReg dMid rn1 = true)
      (hd5 : isPurePairMem d5 = true) :
      DupUbfmAddSpec
        [.instr ⟨w, .UBFM (.low (.reg rd1) w) (.low (.reg rn1) w) immr imms⟩, dMid,
         .instr ⟨w, .UBFM (.low (.reg rd2) w) (.low (.reg rn1) w) immr imms⟩,
         .instr ⟨w, .ADD_e (.low (.reg rd2) w) (.low (.reg rd2) w)
           (.imm { imm := .int64 imv, shift := sh })⟩, d5]
        [.instr ⟨w, .UBFM (.low (.reg rd1) w) (.low (.reg rn1) w) immr imms⟩, dMid,
         .instr ⟨w, .ADD_e (.low (.reg rd2) w) (.low (.reg rd1) w)
           (.imm { imm := .int64 imv, shift := sh })⟩, d5]

public theorem pairDupUbfmAdd_spec {orig out : List Directive}
    (h : pairDupUbfmAdd? orig = some out) : DupUbfmAddSpec orig out := by
  rcases orig with _ | ⟨d1, _ | ⟨dMid, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | _⟩⟩⟩⟩⟩ <;>
    try exact opt_none_ne_some h
  dsimp only [pairDupUbfmAdd?] at h
  cases hu1 : ubfmReg? d1 with | none => rw [hu1] at h; exact opt_none_ne_some h | some p1 =>
  rcases p1 with ⟨w1, rd1, rn1, immr1, imms1⟩; rw [hu1] at h
  cases hu3 : ubfmReg? d3 with | none => rw [hu3] at h; exact opt_none_ne_some h | some p3 =>
  rcases p3 with ⟨w3, rd2, rn3, immr3, imms3⟩; rw [hu3] at h
  cases ha4 : addImmShiftReg? d4 with | none => rw [ha4] at h; exact opt_none_ne_some h | some p4 =>
  rcases p4 with ⟨w4, rd4, rn4, imv, sh⟩; rw [ha4] at h
  obtain ⟨⟨hw3, hw4, hrn3, hne, himr, hims, hrd4, hrn4, hmid1, hmid2, hd5⟩, rfl⟩ := ite_some_eq h
  subst hw3 hw4 hrn3 himr hims; cases hrd4; cases hrn4
  rw [ubfmReg_eq hu1, ubfmReg_eq hu3, addImmShiftReg_eq ha4]
  exact .mk w1 rd1 rn1 rd2 immr1 imms1 imv sh dMid d5 hne hmid1 hmid2 hd5

private theorem isPurePairMem_props {d : Directive} (h : isPurePairMem d = true) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true ∧ isPairMemDir d = true := by
  cases d with
  | instr ins =>
    rcases ins with ⟨_, op⟩; induction op with
    | STR _ _ => exact ⟨⟨_, rfl⟩, rfl, rfl⟩
    | LDR _ src =>
      cases src with | lit _ => exact bool_false_ne_true h | addr _ => exact ⟨⟨_, rfl⟩, rfl, rfl⟩
    | _ => exact bool_false_ne_true h
  | _ => exact bool_false_ne_true h

private theorem pairDupUbfmAdd_props {orig out : List Directive}
    (h : pairDupUbfmAdd? orig = some out) : BlockProps orig out := by
  cases pairDupUbfmAdd_spec h with | mk _ _ _ _ _ _ _ _ dMid d5 _ hmid1 _ hp =>
  have hmid := dirNoWriteReg_props hmid1; have hd5 := isPurePairMem_props hp
  refine ⟨by simp, by simp, fun d hd => ?_, fun d hd => ?_, fun _ => hd5.2.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨⟨_, rfl⟩, rfl⟩ | exact hmid | exact ⟨hd5.1, hd5.2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, rfl⟩ | exact hmid.1 | exact hd5.1

public theorem pairBlock_props {orig out : List Directive} (h : pairBlock? orig = some out) :
    2 ≤ orig.length ∧ 1 ≤ out.length ∧
    (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∀ d ∈ out, ∃ i, d = .instr i) ∧
    (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true) := by
  delta pairBlock? pairAnchorCluster? at h
  cases h1 : pairAnchorSelf? orig with
  | some _ => rw [h1] at h; cases Option.some.inj h; exact pairAnchorSelf_props h1
  | none => rw [h1] at h; cases h2 : pairAnchorKilled? orig with
    | some _ => rw [h2] at h; cases Option.some.inj h; exact pairAnchorKilled_props h2
    | none => rw [h2] at h; cases h3 : pairAnchorRev? orig with
      | some _ => rw [h3] at h; cases Option.some.inj h; exact pairAnchorRev_props h3
      | none => rw [h3] at h; cases h4 : pairDupAddIdx? orig with
        | some _ => rw [h4] at h; cases Option.some.inj h; exact pairDupAddIdx_props h4
        | none => rw [h4] at h; cases h5 : pairDupUbfmAdd? orig with
          | some _ => rw [h5] at h; cases Option.some.inj h; exact pairDupUbfmAdd_props h5
          | none => rw [h5] at h; exact pairWindow_props h

end LeanQbe.T.Arm64
