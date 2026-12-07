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
  | .low (.reg x) _, .low (.reg y) .W64 => decide (x = y)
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
  | .instr ⟨.W64, .STR s a⟩ =>
    match unindexedImm? a with
    | some (b, o) => some (.store .W64 s b o)
    | none => none
  | .instr ⟨.W32, .STR s a⟩ =>
    match unindexedImm? a with
    | some (b, o) => some (.store .W32 s b o)
    | none => none
  | .instr ⟨.W64, .LDR r (.addr a)⟩ =>
    match unindexedImm? a with
    | some (b, o) => some (.load .W64 r b o)
    | none => none
  | .instr ⟨.W32, .LDR r (.addr a)⟩ =>
    match unindexedImm? a with
    | some (b, o) => some (.load .W32 r b o)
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

/-- Single-step adjacency matcher combining two `STR`s into `STP` or two `LDR`s into `LDP`. -/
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
  | _, _ => none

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
  | .instr ⟨.W32, .STR t1 a1⟩ => pairStep3IdxAux? true .W32 t1 a1 d2 d3
  | .instr ⟨.W64, .STR t1 a1⟩ => pairStep3IdxAux? true .W64 t1 a1 d2 d3
  | .instr ⟨.W32, .LDR t1 (.addr a1)⟩ => pairStep3IdxAux? false .W32 t1 a1 d2 d3
  | .instr ⟨.W64, .LDR t1 (.addr a1)⟩ => pairStep3IdxAux? false .W64 t1 a1 d2 d3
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

/-- Combined `3 -> 2` peephole matcher (`indexed`, `movImm` hoist, and commuting `LDR`/`STR`). -/
def pairStep3? (d1 d2 d3 : Directive) : Option (Directive × Directive) :=
  match pairStep3Idx? d1 d2 d3 with
  | some p => some p
  | none =>
    match pairStep3Mov? d1 d2 d3 with
    | some p => some p
    | none => pairStep3Mem? d1 d2 d3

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
  | .instr ⟨.W64, .STP s1 s2 a⟩ =>
    (unindexedImm? a).map fun (b, o) => .stp .W64 s1 s2 b o
  | .instr ⟨.W32, .STP s1 s2 a⟩ =>
    (unindexedImm? a).map fun (b, o) => .stp .W32 s1 s2 b o
  | .instr ⟨.W64, .LDP r1 r2 a⟩ =>
    (unindexedImm? a).map fun (b, o) => .ldp .W64 r1 r2 b o
  | .instr ⟨.W32, .LDP r1 r2 a⟩ =>
    (unindexedImm? a).map fun (b, o) => .ldp .W32 r1 r2 b o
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
  | some r, .low (.reg y) .W64 => decide (r = y)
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
      let init := initRev.reverse
      match oobCandBaseOff? d0, pairCand? dLast with
      | some (xb0, _), some (.load wLast (.low (.reg ra) _) (.low (.reg xb) .W64) oLast) =>
        if xb0 == xb then
          match clusterAnchorOff? xb orig with
          | some anchor =>
            if shiftedOffOk anchor wLast oLast && pairAnchorSelfInitOk ra xb anchor init then
              let shifted := orig.map (shiftAnchorDir ra xb anchor)
              let paired := pairLocal2 shifted
              if 1 + paired.length < orig.length then
                some (mkAddImm64 ra xb anchor :: paired)
              else none
            else none
          | none => none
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
            ra != xb && dirKillsReg killDir ra &&
            cl.all (dirNoTouchReg · ra) &&
            mid.all (dirNoReadReg · ra) with
          | none => none
          | some ra =>
            let shifted := cl.map (shiftAnchorDir ra xb anchor)
            let paired := pairLocal2 shifted
            if 1 + paired.length < cl.length then
              some (mkAddImm64 ra xb anchor :: (paired ++ mid ++ [killDir] ++ tail))
            else none
        else none
  | [] => none

/-- Check Mode 3B (killed-register anchoring): `orig` is `cl ++ mid ++ [killDir, dLast]` (preferred
when `killDir` precedes `dLast`) or `cl ++ mid ++ [killDir]` (when `killDir` is `pairCand?`). -/
def pairAnchorKilled? (orig : List Directive) : Option (List Directive) :=
  if 4 ≤ orig.length ∧ orig.length ≤ 50 then
    match orig.reverse with
    | dLast :: pref1Rev =>
      if (pairCand? dLast).isSome then
        let tryPrev :=
          match pref1Rev with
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
        | some anchor =>
          if orig.all (validAnchorSelfElem xb anchor) then
            let shifted := orig.map (shiftAnchorDir xb xb anchor)
            let paired := pairLocal2 shifted
            if 2 + paired.length < orig.length then
              some (mkAddImm64 xb xb anchor :: (paired ++ [mkSubImm64 xb xb anchor]))
            else none
          else none
        | none => none
      | _, _ => none
    | _, _ => none
  else none

/-- Combined out-of-range struct-cluster anchoring matcher (Modes 3A, 3B, 3C). -/
def pairAnchorCluster? (orig : List Directive) : Option (List Directive) :=
  match pairAnchorSelf? orig with
  | some out => some out
  | none =>
    match pairAnchorKilled? orig with
    | some out => some out
    | none => pairAnchorRev? orig

/-- Unified multi-directive block peephole (`OOB anchor`, `dup ADD_idx CSE`, or `k ≤ 6` window). -/
def pairBlock? (orig : List Directive) : Option (List Directive) :=
  match pairAnchorCluster? orig with
  | some out => some out
  | none =>
    match pairDupAddIdx? orig with
    | some out => some out
    | none => pairWindow? orig

def trimCandRevLen : List Directive → Nat
  | [] => 0
  | d :: rev => if (pairCand? d).isSome then rev.length + 1 else trimCandRevLen rev

def findKillAnchorLen (ds : List Directive) (clLen : Nat) : Nat → Option Nat :=
  let ds50 := ds.take 50
  let n := ds50.length
  let rec go : Nat → Option Nat
    | 0 => none
    | rem + 1 =>
      let off := 16 - rem
      let kIdx := clLen + off
      if kIdx < n then
        let len1 := kIdx + 1
        let len2 := kIdx + 2
        if len1 ≤ n && (pairAnchorKilled? (ds50.take len1)).isSome then some len1
        else if len2 ≤ n && (pairAnchorKilled? (ds50.take len2)).isSome then some len2
        else go rem
      else none
  go

def findDupAddLen (ds : List Directive) : Nat → Option Nat :=
  let ds8 := ds.take 8
  let n := ds8.length
  if !((ds8.drop 2).any fun d => (addIdxExpr? d).isSome) then fun _ => none
  else
    let rec go : Nat → Option Nat
      | 0 => none
      | k + 1 =>
        let len := 8 - k
        if len ≤ n && (pairDupAddIdx? (ds8.take len)).isSome then some len
        else go k
    go

def findWindowLen? (ds : List Directive) : Option Nat :=
  match findGapLen? ds with
  | none => none
  | some gLen =>
    let raw := (ds.take 12).takeWhile isPureMidElem
    let winLen := trimCandRevLen raw.reverse
    if gLen < winLen && (pairWindow? (ds.take winLen)).isSome then some winLen
    else some gLen

/-- Fast O(1)-lookahead block length finder returning `some len` (`2 ≤ len ≤ ds.length`) when
`pairBlock? (ds.take len)` succeeds. -/
def findBlockLen? (ds : List Directive) : Option Nat :=
  match ds with
  | d0 :: _ =>
    match oobCandBaseOff? d0 with
    | some (xb, o0) =>
      let raw := (ds.take 32).takeWhile fun d =>
        match pairCand? d with
        | some (.store w' _ b o) | some (.load w' _ b o) =>
          decide (b = .low (.reg xb) .W64) &&
          decide (o0.toInt - 252 ≤ o.toInt ∧ o.toInt ≤ o0.toInt + 504) &&
          decide (0 < o.toInt ∧ o.toInt < 4096) &&
          decide (o.toInt % regWidthScale w' = 0)
        | none =>
          match aluRW? d with
          | some (_, wr?) => wr? != some xb
          | none => false
      let clLen := trimCandRevLen raw.reverse
      if 3 ≤ clLen then
        if (pairAnchorSelf? (ds.take clLen)).isSome then some clLen
        else
          match findKillAnchorLen ds clLen 17 with
          | some l => some l
          | none =>
            if 5 ≤ clLen && (pairAnchorRev? (ds.take clLen)).isSome then some clLen
            else findWindowLen? ds
      else findWindowLen? ds
    | none =>
      if (pairCand? d0).isSome then findWindowLen? ds
      else if (addIdxExpr? d0).isSome then findDupAddLen ds 5
      else none
  | [] => none

/-- Check whether `ds` has a multi-pair block saving `≥ 2` insns (preferred over `3 -> 2`). -/
def findMultiBlockLen? (ds : List Directive) : Option Nat :=
  match findBlockLen? ds with
  | some len =>
    if 4 ≤ len && hasLenAtLeast len ds then
      match pairBlock? (ds.take len) with
      | some out => if out.length + 2 ≤ len then some len else none
      | none => none
    else none
  | none => none

/-- Fuel-bounded worker for `pairDirs` (structurally recursive on `fuel`). -/
def pairDirsAux : Nat → List Directive → List Directive
  | 0, ds => ds
  | _, [] => []
  | _, [d] => [d]
  | _, [d1, d2] =>
    match pairStep? d1 d2 with
    | some dp => [dp]
    | none => [d1, d2]
  | fuel + 1, d1 :: d2 :: d3 :: rest =>
    match pairStep? d1 d2 with
    | some dp => dp :: pairDirsAux fuel (d3 :: rest)
    | none =>
      let ds := d1 :: d2 :: d3 :: rest
      match pairStep3? d1 d2 d3 with
      | some (dp1, dp2) =>
        match findMultiBlockLen? ds with
        | some len =>
          match pairBlock? (ds.take len) with
          | some out => out ++ pairDirsAux fuel (ds.drop len)
          | none => dp1 :: dp2 :: pairDirsAux fuel rest
        | none => dp1 :: dp2 :: pairDirsAux fuel rest
      | none =>
        match findBlockLen? ds with
        | some len =>
          match pairBlock? (ds.take len) with
          | some out => out ++ pairDirsAux fuel (ds.drop len)
          | none => d1 :: pairDirsAux fuel (d2 :: d3 :: rest)
        | none => d1 :: pairDirsAux fuel (d2 :: d3 :: rest)

/-- Linear pass replacing pairable `2 -> 1`, `3 -> 2`, and generalized `m -> n` (`k ≤ 6` window,
duplicate `ADD_idx` CSE, and OOB struct-cluster anchor) windows with `STP`/`LDP`. -/
def pairDirs : List Directive → List Directive
  | [] => []
  | ds => pairDirsAux ds.length ds

/-- Chunk witnessing whether directives stayed `.single`, fused `2 -> 1` (`.paired`),
fused `3 -> 2` (`.paired3`), or fused `m -> n` via `pairBlock?` (`.block`). -/
inductive PairChunk where
  | single (d : Directive)
  | paired (d1 d2 dp : Directive) (h : pairStep? d1 d2 = some dp)
  | paired3 (d1 d2 d3 dp1 dp2 : Directive) (h : pairStep3? d1 d2 d3 = some (dp1, dp2))
  | block (orig out : List Directive) (h : pairBlock? orig = some out)

/-- Original directive slice represented by a `PairChunk`. -/
def PairChunk.orig : PairChunk → List Directive
  | .single d => [d]
  | .paired d1 d2 _ _ => [d1, d2]
  | .paired3 d1 d2 d3 _ _ _ => [d1, d2, d3]
  | .block orig _ _ => orig

/-- Output directive slice produced by a `PairChunk`. -/
def PairChunk.out : PairChunk → List Directive
  | .single d => [d]
  | .paired _ _ dp _ => [dp]
  | .paired3 _ _ _ dp1 dp2 _ => [dp1, dp2]
  | .block _ out _ => out

/-- Fuel-bounded worker for `pairChunks` (structurally recursive on `fuel`). -/
def pairChunksAux : Nat → List Directive → List PairChunk
  | 0, ds => ds.map .single
  | _, [] => []
  | _, [d] => [.single d]
  | _, [d1, d2] =>
    match h : pairStep? d1 d2 with
    | some dp => [.paired d1 d2 dp h]
    | none => [.single d1, .single d2]
  | fuel + 1, d1 :: d2 :: d3 :: rest =>
    match h : pairStep? d1 d2 with
    | some dp => .paired d1 d2 dp h :: pairChunksAux fuel (d3 :: rest)
    | none =>
      let ds := d1 :: d2 :: d3 :: rest
      match h3 : pairStep3? d1 d2 d3 with
      | some (dp1, dp2) =>
        match findMultiBlockLen? ds with
        | some len =>
          match hb : pairBlock? (ds.take len) with
          | some out => .block (ds.take len) out hb :: pairChunksAux fuel (ds.drop len)
          | none => .paired3 d1 d2 d3 dp1 dp2 h3 :: pairChunksAux fuel rest
        | none => .paired3 d1 d2 d3 dp1 dp2 h3 :: pairChunksAux fuel rest
      | none =>
        match findBlockLen? ds with
        | some len =>
          match hb : pairBlock? (ds.take len) with
          | some out => .block (ds.take len) out hb :: pairChunksAux fuel (ds.drop len)
          | none => .single d1 :: pairChunksAux fuel (d2 :: d3 :: rest)
        | none => .single d1 :: pairChunksAux fuel (d2 :: d3 :: rest)

/-- Decompose `ds` into chunks tracking exact alignment with `pairDirs ds`. -/
def pairChunks : List Directive → List PairChunk
  | [] => []
  | ds => pairChunksAux ds.length ds

private theorem flatMap_single_orig (ds : List Directive) :
    (ds.map PairChunk.single).flatMap PairChunk.orig = ds := by
  induction ds with | nil => rfl | cons d rest ih => simp [PairChunk.orig, ih]

private theorem flatMap_single_out (ds : List Directive) :
    (ds.map PairChunk.single).flatMap PairChunk.out = ds := by
  induction ds with | nil => rfl | cons d rest ih => simp [PairChunk.out, ih]

private theorem pairChunksAux_orig (fuel : Nat) (ds : List Directive) :
    (pairChunksAux fuel ds).flatMap PairChunk.orig = ds := by
  induction fuel generalizing ds with
  | zero => exact flatMap_single_orig ds
  | succ f ih =>
    match ds with
    | [] => rfl
    | [_] => rfl
    | [d1, d2] => dsimp only [pairChunksAux]; split <;> simp [PairChunk.orig]
    | d1 :: d2 :: d3 :: rest =>
      dsimp only [pairChunksAux]
      split
      · simp [PairChunk.orig, ih]
      · split
        · split
          · rename_i len _; split
            · simp only [List.flatMap_cons, PairChunk.orig, ih, List.take_append_drop]
            · simp [PairChunk.orig, ih]
          · simp [PairChunk.orig, ih]
        · split
          · rename_i len _; split
            · simp only [List.flatMap_cons, PairChunk.orig, ih, List.take_append_drop]
            · simp [PairChunk.orig, ih]
          · simp [PairChunk.orig, ih]

private theorem pairChunksAux_paired (fuel : Nat) (ds : List Directive) :
    (pairChunksAux fuel ds).flatMap PairChunk.out = pairDirsAux fuel ds := by
  induction fuel generalizing ds with
  | zero => exact flatMap_single_out ds
  | succ f ih =>
    match ds with
    | [] => rfl
    | [_] => rfl
    | [d1, d2] => dsimp only [pairChunksAux, pairDirsAux]; split <;> simp [PairChunk.out, *]
    | d1 :: d2 :: d3 :: rest =>
      dsimp only [pairChunksAux, pairDirsAux]
      split
      · rename_i h; simp [PairChunk.out, h, ih]
      · rename_i h; simp only [h]
        split
        · rename_i h3; simp only [h3]
          split
          · rename_i len hfm; split
            · rename_i out hb; simp [PairChunk.out, hb, ih]
            · rename_i hb; simp [PairChunk.out, hb, ih]
          · simp [PairChunk.out, ih]
        · rename_i h3; simp only [h3]
          split
          · rename_i len hfl; split
            · rename_i out hb; simp [PairChunk.out, hb, ih]
            · rename_i hb; simp [PairChunk.out, hb, ih]
          · simp [PairChunk.out, ih]

theorem pairChunks_orig (ds : List Directive) :
    (pairChunks ds).flatMap PairChunk.orig = ds := by
  cases ds with | nil => rfl | cons d rest => exact pairChunksAux_orig _ _

theorem pairChunks_paired (ds : List Directive) :
    (pairChunks ds).flatMap PairChunk.out = pairDirs ds := by
  cases ds with | nil => rfl | cons d rest => exact pairChunksAux_paired _ _

/-- True iff `d` can be a memory operand (`d1`/`d2` of `pairStep?`, `d1`/`d3` of `pairStep3?`,
or the final directive of `pairBlock?`). -/
def isPairMemDir : Directive → Bool
  | .instr ⟨.W32, .STR _ _⟩ | .instr ⟨.W64, .STR _ _⟩
  | .instr ⟨.W32, .LDR _ (.addr _)⟩ | .instr ⟨.W64, .LDR _ (.addr _)⟩ => true
  | _ => false

/-- True iff `d` can appear inside a multi-directive pairing chunk (never a label, NOP,
branch, call, return, or PC-relative op). -/
def isPairMidDir : Directive → Bool
  | .instr ⟨_, .ADD_e ..⟩ | .instr ⟨_, .SUB_e ..⟩
  | .instr ⟨_, .ADDS_e ..⟩ | .instr ⟨_, .SUBS_e ..⟩
  | .instr ⟨_, .ADD_s ..⟩ | .instr ⟨_, .SUB_s ..⟩
  | .instr ⟨_, .ADDS_s ..⟩ | .instr ⟨_, .SUBS_s ..⟩
  | .instr ⟨_, .AND_i ..⟩ | .instr ⟨_, .ORR_i ..⟩ | .instr ⟨_, .EOR_i ..⟩ | .instr ⟨_, .ANDS_i ..⟩
  | .instr ⟨_, .AND_s ..⟩ | .instr ⟨_, .ORR_s ..⟩ | .instr ⟨_, .ORN_s ..⟩
  | .instr ⟨_, .EOR_s ..⟩ | .instr ⟨_, .BIC_s ..⟩ | .instr ⟨_, .EON_s ..⟩
  | .instr ⟨_, .ANDS_s ..⟩ | .instr ⟨_, .BICS_s ..⟩
  | .instr ⟨_, .MOVZ ..⟩ | .instr ⟨_, .MOVK ..⟩ | .instr ⟨_, .MOVN ..⟩
  | .instr ⟨_, .UBFM ..⟩ | .instr ⟨_, .SBFM ..⟩ | .instr ⟨_, .EXTR ..⟩
  | .instr ⟨_, .CLZ ..⟩ | .instr ⟨_, .CLS ..⟩ | .instr ⟨_, .RBIT ..⟩
  | .instr ⟨_, .REV ..⟩ | .instr ⟨_, .REV16 ..⟩ | .instr ⟨_, .REV32 ..⟩
  | .instr ⟨_, .LSLV ..⟩ | .instr ⟨_, .LSRV ..⟩ | .instr ⟨_, .ASRV ..⟩ | .instr ⟨_, .RORV ..⟩
  | .instr ⟨_, .MADD ..⟩ | .instr ⟨_, .MSUB ..⟩
  | .instr ⟨_, .SMADDL ..⟩ | .instr ⟨_, .UMADDL ..⟩
  | .instr ⟨_, .SMSUBL ..⟩ | .instr ⟨_, .UMSUBL ..⟩
  | .instr ⟨_, .SMULH ..⟩ | .instr ⟨_, .UMULH ..⟩
  | .instr ⟨_, .SDIV ..⟩ | .instr ⟨_, .UDIV ..⟩
  | .instr ⟨_, .ADC ..⟩ | .instr ⟨_, .ADCS ..⟩ | .instr ⟨_, .SBC ..⟩ | .instr ⟨_, .SBCS ..⟩
  | .instr ⟨_, .CSEL ..⟩ | .instr ⟨_, .CSINC ..⟩ | .instr ⟨_, .CSINV ..⟩ | .instr ⟨_, .CSNEG ..⟩
  | .instr ⟨_, .CCMP_reg ..⟩ | .instr ⟨_, .CCMP_imm ..⟩
  | .instr ⟨_, .CCMN_reg ..⟩ | .instr ⟨_, .CCMN_imm ..⟩
  | .instr ⟨_, .LDP ..⟩ | .instr ⟨_, .STP ..⟩
  | .instr ⟨_, .LDRB ..⟩ | .instr ⟨_, .LDRSB ..⟩ | .instr ⟨_, .LDRH ..⟩
  | .instr ⟨_, .LDRSH ..⟩ | .instr ⟨_, .LDRSW ..⟩
  | .instr ⟨_, .LDR _ (.lit (.pool _))⟩
  | .instr ⟨_, .STR ..⟩ | .instr ⟨_, .LDR _ (.addr _)⟩ => true
  | _ => false

private theorem mkUnindexedImm_of_unindexedImm {a : AddrExpr} {b : RegOrSp .W64} {o : Int64}
    (h : unindexedImm? a = some (b, o)) : a = mkUnindexedImm b o := by
  cases a with | mk base off =>
    cases off with
    | imm ia =>
      rcases ia with ⟨imm, idx⟩
      cases imm <;> cases idx <;> simp [unindexedImm?] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | reg _ => simp [unindexedImm?] at h

theorem mkIndexedAddr_of_indexedAddr {a : AddrExpr} {rb ri : XReg} {zext : Bool}
    {amt : MemExtendAmount} (h : indexedAddr? a = some (rb, ri, zext, amt)) :
    a = mkIndexedAddr rb ri zext amt := by
  rcases a with ⟨base, off⟩
  rcases base with ⟨b, wb⟩
  cases b <;> try (simp [indexedAddr?] at h; done)
  cases off with
  | imm _ => simp [indexedAddr?] at h
  | reg mr =>
    rcases mr with ⟨⟨w, reg⟩, ext⟩
    rcases reg with ⟨xr, wr⟩
    rcases ext with ⟨ty, a'⟩
    cases w <;> cases xr <;> cases ty <;> simp [indexedAddr?] at h
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem pairCand_toDir {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    d = c.toDir := by
  revert h
  fun_cases pairCand? d
  all_goals
    intro h
    first
    | contradiction
    | (rename_i hImm; cases h; rw [mkUnindexedImm_of_unindexedImm hImm]; rfl)

theorem pairCand_isPairMemDir {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    isPairMemDir d = true := by
  rw [pairCand_toDir h]
  cases c with
  | store w _ _ _ => cases w <;> rfl
  | load w _ _ _ => cases w <;> rfl

private theorem pairStoreAux_isInstr {w : RegWidth} {s1 s2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairStoreAux? w s1 b1 o1 s2 b2 o2 = some dp) : ∃ ip, dp = .instr ip := by
  dsimp only [pairStoreAux?] at h
  split at h
  · cases h_off : pairOffsets? w o1 o2 <;> simp only [h_off, Option.some.injEq] at h
    · cases h
    · exact ⟨_, h.symm⟩
  · cases h

private theorem pairLoadAux_isInstr {w : RegWidth} {r1 r2 : RegOrZr w}
    {b1 b2 : RegOrSp .W64} {o1 o2 : Int64} {dp : Directive}
    (h : pairLoadAux? w r1 b1 o1 r2 b2 o2 = some dp) : ∃ ip, dp = .instr ip := by
  dsimp only [pairLoadAux?] at h
  split at h
  · cases h_off : pairOffsets? w o1 o2 <;> simp only [h_off, Option.some.injEq] at h
    · cases h
    · exact ⟨_, h.symm⟩
  · cases h

theorem pairStep_isInstr {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ ip, dp = .instr ip) := by
  dsimp only [pairStep?] at h
  cases hc1 : pairCand? d1 with
  | none => simp [hc1] at h
  | some c1 =>
    have hd1 := pairCand_toDir hc1
    cases hc2 : pairCand? d2 with
    | none => simp [hc1, hc2] at h
    | some c2 =>
      have hd2 := pairCand_toDir hc2
      have h1 : ∃ i1, d1 = .instr i1 := by
        cases c1 <;> exact ⟨_, by simpa [PairCand.toDir] using hd1⟩
      have h2 : ∃ i2, d2 = .instr i2 := by
        cases c2 <;> exact ⟨_, by simpa [PairCand.toDir] using hd2⟩
      refine ⟨h1, h2, ?_⟩
      simp only [hc1, hc2] at h
      cases c1 with
      | store w1 s1 b1 o1 =>
        cases c2 with
        | store w2 s2 b2 o2 =>
          cases w1 <;> cases w2
          · exact pairStoreAux_isInstr h
          · simp at h
          · simp at h
          · exact pairStoreAux_isInstr h
        | load _ _ _ _ => cases w1 <;> simp at h
      | load w1 r1 b1 o1 =>
        cases c2 with
        | store _ _ _ _ => cases w1 <;> simp at h
        | load w2 r2 b2 o2 =>
          cases w1 <;> cases w2
          · exact pairLoadAux_isInstr h
          · simp at h
          · simp at h
          · exact pairLoadAux_isInstr h

theorem pairStep_isPairMemDir {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) :
    isPairMemDir d1 = true ∧ isPairMemDir d2 = true := by
  dsimp only [pairStep?] at h
  cases hc1 : pairCand? d1 with
  | none => simp [hc1] at h
  | some c1 =>
    cases hc2 : pairCand? d2 with
    | none => simp [hc1, hc2] at h
    | some c2 => exact ⟨pairCand_isPairMemDir hc1, pairCand_isPairMemDir hc2⟩

private theorem mkAddIdxX16_props (rb ri : XReg) (zext : Bool) (amt : MemExtendAmount) :
    (∃ i, mkAddIdxX16 rb ri zext amt = .instr i) ∧
    isPairMidDir (mkAddIdxX16 rb ri zext amt) = true := by
  cases zext <;> exact ⟨⟨_, rfl⟩, rfl⟩

private theorem movImmDst_props {d : Directive} {r : XReg} (h : movImmDst? d = some r) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  revert h
  fun_cases movImmDst? d <;> intro h
  all_goals first | contradiction | exact ⟨⟨_, rfl⟩, rfl⟩

private theorem pairStep3IdxAux_props {isStore : Bool} {w : RegWidth} {t1 : RegOrZr w}
    {a1 : AddrExpr} {d2 d3 dp1 dp2 : Directive}
    (h : pairStep3IdxAux? isStore w t1 a1 d2 d3 = some (dp1, dp2)) :
    (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    isPairMidDir d2 = true ∧ isPairMemDir d3 = true := by
  dsimp only [pairStep3IdxAux?] at h
  cases hi : indexedAddr? a1 with
  | none => simp [hi] at h
  | some p =>
    rcases p with ⟨rb, ri, zext, amt⟩
    cases hc3 : pairCand? d3 with
    | none => simp [hi, hc3] at h
    | some c3 =>
      simp only [hi, hc3] at h
      split at h
      · rename_i hcond
        have hd2 := hcond.1
        have hmid := mkAddIdxX16_props rb ri zext amt
        rw [← hd2] at hmid
        have hm3 := pairCand_isPairMemDir hc3
        have hi3 : ∃ i3, d3 = .instr i3 := by
          have hd3 := pairCand_toDir hc3
          cases c3 <;> exact ⟨_, by simpa [PairCand.toDir] using hd3⟩
        have hdp : dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
          cases isStore <;> cases w <;> cases c3
          all_goals try (rename_i w3 _ _ _; cases w3)
          all_goals try dsimp only at h
          all_goals try (cases h; done)
          all_goals
            split at h
            · rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              first
              | exact ⟨rfl, pairStoreAux_isInstr hq⟩
              | exact ⟨rfl, pairLoadAux_isInstr hq⟩
            · cases h
        rcases hdp with ⟨rfl, hip2⟩
        exact ⟨hmid.1, hi3, hmid.1, hip2, hmid.2, hm3⟩
      · cases h

private theorem pairStep3Idx_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Idx? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    isPairMemDir d1 = true ∧ isPairMidDir d2 = true ∧ isPairMemDir d3 = true := by
  revert h
  fun_cases pairStep3Idx? d1 d2 d3 <;> intro h
  all_goals first
    | contradiction
    | (obtain ⟨h2, h3, hp1, hp2, hm2, hm3⟩ := pairStep3IdxAux_props h
       exact ⟨⟨_, rfl⟩, h2, h3, hp1, hp2, rfl, hm2, hm3⟩)

private theorem pairStep3Mov_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Mov? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    isPairMemDir d1 = true ∧ isPairMidDir d2 = true ∧ isPairMemDir d3 = true := by
  dsimp only [pairStep3Mov?] at h
  cases hc1 : pairCand? d1 with
  | none => simp [hc1] at h
  | some c1 =>
    cases hm : movImmDst? d2 with
    | none => simp [hc1, hm] at h
    | some d =>
      cases hc3 : pairCand? d3 with
      | none => simp [hc1, hm, hc3] at h
      | some c3 =>
        simp only [hc1, hm, hc3] at h
        have hi1 : ∃ i1, d1 = .instr i1 := by
          have := pairCand_toDir hc1; cases c1 <;> exact ⟨_, by simpa [PairCand.toDir] using this⟩
        have hi3 : ∃ i3, d3 = .instr i3 := by
          have := pairCand_toDir hc3; cases c3 <;> exact ⟨_, by simpa [PairCand.toDir] using this⟩
        obtain ⟨hi2, hmid⟩ := movImmDst_props hm
        have hm1 := pairCand_isPairMemDir hc1
        have hm3 := pairCand_isPairMemDir hc3
        have hdp : dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
          cases c1 <;> cases c3
          all_goals try (rename_i w1 _ _ _ w3 _ _ _; cases w1 <;> cases w3)
          all_goals try dsimp only at h
          all_goals try (cases h; done)
          all_goals
            split at h
            · rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              exact ⟨rfl, pairStoreAux_isInstr hq⟩
            · cases h
        rcases hdp with ⟨rfl, hip2⟩
        exact ⟨hi1, hi2, hi3, hi2, hip2, hm1, hmid, hm3⟩

private theorem pairStep3Mem_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3Mem? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    isPairMemDir d1 = true ∧ isPairMidDir d2 = true ∧ isPairMemDir d3 = true := by
  dsimp only [pairStep3Mem?] at h
  cases hc1 : pairCand? d1 with
  | none => simp [hc1] at h
  | some c1 =>
    cases hc2 : pairCand? d2 with
    | none => simp [hc1, hc2] at h
    | some c2 =>
      cases hc3 : pairCand? d3 with
      | none => simp [hc1, hc2, hc3] at h
      | some c3 =>
        simp only [hc1, hc2, hc3] at h
        have hi1 : ∃ i1, d1 = .instr i1 := by
          have := pairCand_toDir hc1; cases c1 <;> exact ⟨_, by simpa [PairCand.toDir] using this⟩
        have hi2 : ∃ i2, d2 = .instr i2 := by
          have := pairCand_toDir hc2; cases c2 <;> exact ⟨_, by simpa [PairCand.toDir] using this⟩
        have hi3 : ∃ i3, d3 = .instr i3 := by
          have := pairCand_toDir hc3; cases c3 <;> exact ⟨_, by simpa [PairCand.toDir] using this⟩
        have hm1 := pairCand_isPairMemDir hc1
        have hm2 : isPairMidDir d2 = true := by
          have hd2 := pairCand_toDir hc2
          rw [hd2]; cases c2 with
          | store w _ _ _ => cases w <;> rfl
          | load w _ _ _ => cases w <;> rfl
        have hm3 := pairCand_isPairMemDir hc3
        have hdp : dp1 = d2 ∧ ∃ ip2, dp2 = .instr ip2 := by
          cases c1 <;> cases c2 <;> cases c3
          all_goals try (rename_i w1 _ _ _ _ _ _ _ w3 _ _ _; cases w1 <;> cases w3)
          all_goals try dsimp only at h
          all_goals try (cases h; done)
          all_goals
            split at h
            · rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              first
              | exact ⟨rfl, pairStoreAux_isInstr hq⟩
              | exact ⟨rfl, pairLoadAux_isInstr hq⟩
            · cases h
        rcases hdp with ⟨rfl, hip2⟩
        exact ⟨hi1, hi2, hi3, hi2, hip2, hm1, hm2, hm3⟩

theorem pairStep3_props {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) ∧
    isPairMemDir d1 = true ∧ isPairMidDir d2 = true ∧ isPairMemDir d3 = true := by
  dsimp only [pairStep3?] at h
  cases h1 : pairStep3Idx? d1 d2 d3 with
  | some p =>
    simp only [h1, Option.some.injEq] at h; subst h
    exact pairStep3Idx_props h1
  | none =>
    simp only [h1] at h
    cases h2 : pairStep3Mov? d1 d2 d3 with
    | some p =>
      simp only [h2, Option.some.injEq] at h; subst h
      exact pairStep3Mov_props h2
    | none =>
      simp only [h2] at h
      exact pairStep3Mem_props h

theorem pairStep3_isInstr {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) :
    (∃ i1, d1 = .instr i1) ∧ (∃ i2, d2 = .instr i2) ∧ (∃ i3, d3 = .instr i3) ∧
    (∃ ip1, dp1 = .instr ip1) ∧ (∃ ip2, dp2 = .instr ip2) := by
  obtain ⟨h1, h2, h3, hp1, hp2, _⟩ := pairStep3_props h
  exact ⟨h1, h2, h3, hp1, hp2⟩

theorem pairStep_not_label {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) (l : String) :
    d1 ≠ .label l ∧ d2 ≠ .label l ∧ dp ≠ .label l := by
  obtain ⟨⟨i1, rfl⟩, ⟨i2, rfl⟩, ⟨ip, rfl⟩⟩ := pairStep_isInstr h
  exact ⟨by simp, by simp, by simp⟩

theorem pairStep3_not_label {d1 d2 d3 dp1 dp2 : Directive}
    (h : pairStep3? d1 d2 d3 = some (dp1, dp2)) (l : String) :
    d1 ≠ .label l ∧ d2 ≠ .label l ∧ d3 ≠ .label l ∧ dp1 ≠ .label l ∧ dp2 ≠ .label l := by
  obtain ⟨⟨i1, rfl⟩, ⟨i2, rfl⟩, ⟨i3, rfl⟩, ⟨ip1, rfl⟩, ⟨ip2, rfl⟩⟩ := pairStep3_isInstr h
  exact ⟨by simp, by simp, by simp, by simp, by simp⟩

private theorem getLast_of_reverse_cons {α : Type} {l rev : List α} {x : α}
    (hr : l.reverse = x :: rev) (hne : l ≠ []) : l.getLast hne = x := by
  have h1 : l = rev.reverse ++ [x] := by
    have := congrArg List.reverse hr
    simpa [List.reverse_cons] using this
  subst h1; simp

private theorem aluRW_props {d : Directive} {p : List XRegOrSp × Option XReg}
    (h : aluRW? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | label _ | byteArray _ | word _ _ => simp [aluRW?] at h
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases op with
    | LDR dst src =>
      cases src with
      | addr _ => simp [aluRW?] at h
      | lit l =>
        cases l with
        | addr _ => simp [aluRW?] at h
        | pool _ => exact ⟨⟨_, rfl⟩, rfl⟩
    | _ =>
      first | (simp [aluRW?] at h; done) | exact ⟨⟨_, rfl⟩, rfl⟩

private theorem pairMemPair_props {d : Directive} {p : PairMemPair}
    (h : pairMemPair? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | label _ | byteArray _ | word _ _ => simp [pairMemPair?] at h
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases w <;> cases op <;> try (simp [pairMemPair?] at h; done)
    all_goals exact ⟨⟨_, rfl⟩, rfl⟩

private theorem otherLoadRW_props {d : Directive} {p : List XRegOrSp × Option XReg}
    (h : otherLoadRW? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | label _ | byteArray _ | word _ _ => simp [otherLoadRW?] at h
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases op with
    | LDR dst src =>
      cases src with
      | lit _ => simp [otherLoadRW?] at h
      | addr _ => exact ⟨⟨_, rfl⟩, rfl⟩
    | LDRSW dst src =>
      cases src with
      | lit _ => simp [otherLoadRW?] at h
      | addr _ => exact ⟨⟨_, rfl⟩, rfl⟩
    | _ =>
      first | (simp [otherLoadRW?] at h; done) | exact ⟨⟨_, rfl⟩, rfl⟩

private theorem pairCand_props {d : Directive} {c : PairCand}
    (h : pairCand? d = some c) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true ∧ isPairMemDir d = true := by
  have hd := pairCand_toDir h
  rw [hd]
  cases c with
  | store w _ _ _ => cases w <;> exact ⟨⟨_, rfl⟩, rfl, rfl⟩
  | load w _ _ _ => cases w <;> exact ⟨⟨_, rfl⟩, rfl, rfl⟩

private theorem dirCommutesWithCand_props {c : PairCand} {d : Directive}
    (h : dirCommutesWithCand c d = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  dsimp only [dirCommutesWithCand] at h
  cases ha : aluRW? d with
  | some _ => exact aluRW_props ha
  | none =>
    cases hc : pairCand? d with
    | some _ => have := pairCand_props hc; exact ⟨this.1, this.2.1⟩
    | none =>
      cases hp : pairMemPair? d with
      | some _ => exact pairMemPair_props hp
      | none =>
        cases ho : otherLoadRW? d with
        | some _ => exact otherLoadRW_props ho
        | none => cases c <;> simp [ha, hc, hp, ho] at h

private theorem dirNoReadReg_props {d : Directive} {x : XReg}
    (h : dirNoReadReg d x = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  dsimp only [dirNoReadReg] at h
  cases ha : aluRW? d with
  | some _ => exact aluRW_props ha
  | none =>
    cases hc : pairCand? d with
    | some _ => have := pairCand_props hc; exact ⟨this.1, this.2.1⟩
    | none =>
      cases hp : pairMemPair? d with
      | some _ => exact pairMemPair_props hp
      | none =>
        cases ho : otherLoadRW? d with
        | some _ => exact otherLoadRW_props ho
        | none => simp [ha, hc, hp, ho] at h

private theorem dirNoWriteReg_props {d : Directive} {x : XReg}
    (h : dirNoWriteReg d x = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  dsimp only [dirNoWriteReg] at h
  cases ha : aluRW? d with
  | some _ => exact aluRW_props ha
  | none =>
    cases hc : pairCand? d with
    | some _ => have := pairCand_props hc; exact ⟨this.1, this.2.1⟩
    | none =>
      cases hp : pairMemPair? d with
      | some _ => exact pairMemPair_props hp
      | none =>
        cases ho : otherLoadRW? d with
        | some _ => exact otherLoadRW_props ho
        | none => simp [ha, hc, hp, ho] at h

private theorem dirKillsReg_props {d : Directive} {x : XReg}
    (h : dirKillsReg d x = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  dsimp only [dirKillsReg] at h
  cases ha : aluRW? d with
  | some _ => exact aluRW_props ha
  | none =>
    cases hc : pairCand? d with
    | some _ => have := pairCand_props hc; exact ⟨this.1, this.2.1⟩
    | none =>
      cases ho : otherLoadRW? d with
      | some _ => exact otherLoadRW_props ho
      | none => simp [ha, hc, ho] at h

private theorem addIdxExpr_props {d : Directive} {p : XReg × XReg × XReg × Bool × MemExtendAmount}
    (h : addIdxExpr? d = some p) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  cases d with
  | label _ | byteArray _ | word _ _ => simp [addIdxExpr?] at h
  | instr ins =>
    rcases ins with ⟨w, op⟩
    cases w <;> cases op <;> try (simp [addIdxExpr?] at h; done)
    all_goals exact ⟨⟨_, rfl⟩, rfl⟩

private theorem validAnchorElem_props {xb : XReg} {anchor : Int64} {d : Directive}
    (h : validAnchorElem xb anchor d = true) : (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  dsimp only [validAnchorElem] at h
  cases hc : pairCand? d with
  | some _ => have := pairCand_props hc; exact ⟨this.1, this.2.1⟩
  | none =>
    cases ha : aluRW? d with
    | some _ => exact aluRW_props ha
    | none => simp [hc, ha] at h

private theorem shiftAnchorDir_isInstr (ra xb : XReg) (anchor : Int64) {d : Directive}
    (hi : ∃ i, d = .instr i) : ∃ i, shiftAnchorDir ra xb anchor d = .instr i := by
  dsimp only [shiftAnchorDir]
  cases pairCand? d with
  | none => exact hi
  | some c => cases c <;> (dsimp only; split <;> first | exact ⟨_, rfl⟩ | exact hi)

private theorem isPureMidElem_props {d : Directive} (h : isPureMidElem d = true) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  dsimp only [isPureMidElem] at h
  simp only [Bool.or_eq_true, Option.isSome_iff_exists] at h
  rcases h with ((⟨_, ha⟩ | ⟨_, hc⟩) | ⟨_, hp⟩) | ⟨_, ho⟩
  · exact aluRW_props ha
  · have := pairCand_props hc; exact ⟨this.1, this.2.1⟩
  · exact pairMemPair_props hp
  · exact otherLoadRW_props ho

private theorem pairGapSplit_props {orig : List Directive} {sink : Bool} {dp : Directive}
    {mid : List Directive} (h : pairGapSplit? orig = some (sink, dp, mid)) :
    (∃ i, dp = .instr i) ∧ (∀ d ∈ mid, (∃ i, d = .instr i) ∧ isPairMidDir d = true) := by
  dsimp only [pairGapSplit?] at h
  split at h
  · cases orig with
    | nil => simp at h
    | cons d1 tail =>
      cases hrev : tail.reverse with
      | nil => simp [hrev] at h
      | cons d2 midRev =>
        simp only [hrev] at h
        cases hc1 : pairCand? d1 with
        | none => simp [hc1] at h
        | some c1 =>
          cases hc2 : pairCand? d2 with
          | none => simp [hc1, hc2] at h
          | some c2 =>
            cases hs : pairStep? d1 d2 with
            | none => simp [hc1, hc2, hs] at h
            | some dp' =>
              simp only [hc1, hc2, hs] at h
              split at h
              · rename_i hall
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, rfl⟩
                exact ⟨(pairStep_isInstr hs).2.2,
                  fun d hd => dirCommutesWithCand_props (List.all_eq_true.mp hall d hd)⟩
              · split at h
                · rename_i hall
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl, rfl⟩
                  exact ⟨(pairStep_isInstr hs).2.2,
                    fun d hd => dirCommutesWithCand_props (List.all_eq_true.mp hall d hd)⟩
                · cases h
  · cases h

private theorem pairLocalAux_isInstr (fuel : Nat) (ds : List Directive)
    (hi : ∀ d ∈ ds, ∃ i, d = .instr i) :
    ∀ d ∈ pairLocalAux fuel ds, ∃ i, d = .instr i := by
  induction fuel generalizing ds with
  | zero => exact hi
  | succ fuel ih =>
    match ds with
    | [] => intro _ h; simp [pairLocalAux] at h
    | [d0] =>
      intro x hx; simp [pairLocalAux] at hx; subst hx
      exact hi _ List.mem_cons_self
    | d1 :: d2 :: rest =>
      dsimp only [pairLocalAux]
      split
      · rename_i dp hs
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hr
        · exact (pairStep_isInstr hs).2.2
        · exact ih rest
            (fun x hx => hi x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) d hr
      · cases hfl : findGapLen? (d1 :: d2 :: rest) with
        | none =>
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hr
          · exact hi _ List.mem_cons_self
          · exact ih (d2 :: rest) (fun x hx => hi x (List.mem_cons_of_mem _ hx)) d hr
        | some len =>
          simp only
          split
          · rename_i hlen
            cases hg : pairGapSplit? ((d1 :: d2 :: rest).take len) with
            | none =>
              intro d hd
              rcases List.mem_cons.mp hd with rfl | hr
              · exact hi _ List.mem_cons_self
              · exact ih (d2 :: rest) (fun x hx => hi x (List.mem_cons_of_mem _ hx)) d hr
            | some p =>
              rcases p with ⟨sink, dp, mid⟩
              have hgp := pairGapSplit_props hg
              cases sink
              · intro d hd
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
                rcases hd with (hm1 | rfl) | hr
                · exact ih mid (fun x hx => (hgp.2 x hx).1) d hm1
                · exact hgp.1
                · exact ih ((d1 :: d2 :: rest).drop len)
                    (fun x hx => hi x (List.mem_of_mem_drop hx)) d hr
              · intro d hd
                rcases List.mem_cons.mp hd with rfl | hr
                · exact hgp.1
                · exact ih (mid ++ (d1 :: d2 :: rest).drop len)
                    (fun x hx => (List.mem_append.mp hx).elim
                      (fun h1 => (hgp.2 x h1).1) (fun h2 => hi x (List.mem_of_mem_drop h2))) d hr
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hr
            · exact hi _ List.mem_cons_self
            · exact ih (d2 :: rest) (fun x hx => hi x (List.mem_cons_of_mem _ hx)) d hr

private theorem pairLocal_isInstr (ds : List Directive) (hi : ∀ d ∈ ds, ∃ i, d = .instr i) :
    ∀ d ∈ pairLocal ds, ∃ i, d = .instr i :=
  pairLocalAux_isInstr ds.length ds hi

private theorem pairLocal2_isInstr (ds : List Directive) (hi : ∀ d ∈ ds, ∃ i, d = .instr i) :
    ∀ d ∈ pairLocal2 ds, ∃ i, d = .instr i :=
  pairLocal_isInstr (pairLocal ds) (pairLocal_isInstr ds hi)

private theorem pairWindow_props {orig out : List Directive} (h : pairWindow? orig = some out) :
    2 ≤ orig.length ∧ 1 ≤ out.length ∧
    (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∀ d ∈ out, ∃ i, d = .instr i) ∧
    (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true) := by
  dsimp only [pairWindow?] at h
  split at h
  · rename_i hlen
    cases orig with
    | nil => simp at hlen
    | cons d0 tail =>
      cases hrev : (d0 :: tail).reverse with
      | nil => simp at hrev
      | cons dLast initRev =>
        simp only [hrev] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hcond
          rcases hcond with ⟨⟨⟨_, _⟩, ⟨cL, hcL⟩⟩, hall⟩
          have hpL := pairCand_props hcL
          have horig : ∀ d ∈ (d0 :: tail), (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
            fun d hd => isPureMidElem_props (List.all_eq_true.mp hall d hd)
          split at h
          · rename_i hsz
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
            simp only [Option.some.injEq] at h; subst h
            refine ⟨by omega, hsz.1, horig,
              pairLocal2_isInstr _ (fun d hd => (horig d hd).1), ?_⟩
            intro hne
            rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2
          · cases h
        · cases h
  · cases h

private theorem pairDupAddIdx_props {orig out : List Directive}
    (h : pairDupAddIdx? orig = some out) :
    2 ≤ orig.length ∧ 1 ≤ out.length ∧
    (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∀ d ∈ out, ∃ i, d = .instr i) ∧
    (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true) := by
  dsimp only [pairDupAddIdx?] at h
  split at h
  · rename_i hlen
    cases orig with
    | nil => simp at hlen
    | cons dAdd1 rest =>
      cases hrev : rest.reverse with
      | nil => simp [hrev] at h
      | cons dMem2 r1 =>
        cases r1 with
        | nil => simp [hrev] at h
        | cons dAdd2 r2 =>
          cases r2 with
          | nil => simp [hrev] at h
          | cons dMem1 preRev =>
            have hrest : rest = preRev.reverse ++ [dMem1, dAdd2, dMem2] := by
              have := congrArg List.reverse hrev
              simpa [List.reverse_cons, List.append_assoc] using this
            simp only [hrev] at h
            cases ha1 : addIdxExpr? dAdd1 with
            | none => simp [ha1] at h
            | some p1 =>
              rcases p1 with ⟨rd1, rb1, ri1, z1, a1⟩
              cases ha2 : addIdxExpr? dAdd2 with
              | none => simp [ha1, ha2] at h
              | some p2 =>
                rcases p2 with ⟨rd2, rb2, ri2, z2, a2⟩
                cases hc1 : pairCand? dMem1 with
                | none => simp [ha1, ha2, hc1] at h
                | some c1 =>
                  cases hc2 : pairCand? dMem2 with
                  | none => simp [ha1, ha2, hc1, hc2] at h
                  | some c2 =>
                    simp only [ha1, ha2, hc1, hc2] at h
                    split at h
                    · rename_i hcond
                      have hpre : ∀ d ∈ preRev.reverse,
                          (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
                        intro d hd
                        have h1 : (preRev.reverse.all fun d =>
                            dirNoWriteReg d rd1 && dirNoWriteReg d rb1 &&
                              dirNoWriteReg d ri1) = true := by
                          simp only [Bool.and_eq_true] at hcond
                          exact hcond.1.1.1.2
                        have h2 := List.all_eq_true.mp h1 d hd
                        simp only [Bool.and_eq_true] at h2
                        exact dirNoWriteReg_props h2.1.1
                      have hpa1 := addIdxExpr_props ha1
                      have hpa2 := addIdxExpr_props ha2
                      have hpc1 := pairCand_props hc1
                      have hpc2 := pairCand_props hc2
                      have horig : ∀ d ∈ (dAdd1 :: rest),
                          (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
                        intro d hd
                        rw [hrest] at hd
                        simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
                                or_false] at hd
                        rcases hd with rfl | hp | rfl | rfl | rfl
                        · exact hpa1
                        · exact hpre d hp
                        · exact ⟨hpc1.1, hpc1.2.1⟩
                        · exact hpa2
                        · exact ⟨hpc2.1, hpc2.2.1⟩
                      have hlast : ∀ (hne : (dAdd1 :: rest) ≠ []),
                          isPairMemDir ((dAdd1 :: rest).getLast hne) = true := by
                        intro hne
                        have hrev_full : (dAdd1 :: rest).reverse =
                            dMem2 :: (dAdd2 :: dMem1 :: preRev ++ [dAdd1]) := by
                          simp [List.reverse_cons, hrev]
                        rw [getLast_of_reverse_cons hrev_full hne]; exact hpc2.2.2
                      cases c1 <;> cases c2 <;> try (simp at h; done)
                      · dsimp only at h
                        split at h
                        · split at h
                          · rename_i dp hps
                            have hdp := (pairStep_isInstr hps).2.2
                            split at h
                            · simp only [Option.some.injEq] at h; subst h
                              refine ⟨by omega, by simp, horig, ?_, hlast⟩
                              intro d hd
                              simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
                                or_false] at hd
                              rcases hd with rfl | hp | rfl | rfl
                              · exact hpa1.1
                              · exact (hpre d hp).1
                              · exact hdp
                              · exact ⟨_, rfl⟩
                            · split at h
                              · simp only [Option.some.injEq] at h; subst h
                                refine ⟨by omega, by simp, horig, ?_, hlast⟩
                                intro d hd
                                simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
                                or_false] at hd
                                rcases hd with rfl | hp | rfl | rfl
                                · exact hpa1.1
                                · exact (hpre d hp).1
                                · exact ⟨_, rfl⟩
                                · exact hdp
                              · cases h
                          · cases h
                        · cases h
                      · dsimp only at h
                        split at h
                        · split at h
                          · rename_i dp hps
                            have hdp := (pairStep_isInstr hps).2.2
                            split at h
                            · simp only [Option.some.injEq] at h; subst h
                              refine ⟨by omega, by simp, horig, ?_, hlast⟩
                              intro d hd
                              simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
                                or_false] at hd
                              rcases hd with rfl | hp | rfl
                              · exact hpa1.1
                              · exact (hpre d hp).1
                              · exact hdp
                            · split at h
                              · simp only [Option.some.injEq] at h; subst h
                                refine ⟨by omega, by simp, horig, ?_, hlast⟩
                                intro d hd
                                simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
                                or_false] at hd
                                rcases hd with rfl | hp | rfl | rfl
                                · exact hpa1.1
                                · exact (hpre d hp).1
                                · exact hdp
                                · exact ⟨_, rfl⟩
                              · split at h
                                · simp only [Option.some.injEq] at h; subst h
                                  refine ⟨by omega, by simp, horig, ?_, hlast⟩
                                  intro d hd
                                  simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
                                or_false] at hd
                                  rcases hd with rfl | hp | rfl | rfl
                                  · exact hpa1.1
                                  · exact (hpre d hp).1
                                  · exact ⟨_, rfl⟩
                                  · exact hdp
                                · cases h
                          · cases h
                        · cases h
                    · cases h
  · cases h

theorem splitClusterMid_append (xb : XReg) (anchor : Int64) (ds : List Directive) :
    (splitClusterMid xb anchor ds).1 ++ (splitClusterMid xb anchor ds).2 = ds ∧
    (∀ d ∈ (splitClusterMid xb anchor ds).1, validAnchorElem xb anchor d = true) := by
  dsimp only [splitClusterMid]
  suffices h1 : ∀ l acc,
      (∀ d ∈ acc, validAnchorElem xb anchor d = true) →
      let p := splitClusterMid.takeValid xb anchor l acc
      p.1 ++ p.2 = acc.reverse ++ l ∧ ∀ d ∈ p.1, validAnchorElem xb anchor d = true by
    have htv := h1 ds [] (fun _ h => by simp at h)
    dsimp only at htv
    simp only [List.reverse_nil, List.nil_append] at htv
    generalize splitClusterMid.takeValid xb anchor ds [] = tv at htv ⊢
    rcases tv with ⟨cand, rest⟩
    rcases htv with ⟨hcat, hval⟩
    suffices h2 : ∀ rev midAcc,
        (∀ d ∈ rev, validAnchorElem xb anchor d = true) →
        let q := splitClusterMid.trimRev rev midAcc
        q.1 ++ q.2 = rev.reverse ++ midAcc ∧ ∀ d ∈ q.1, validAnchorElem xb anchor d = true by
      have htr := h2 cand.reverse [] (fun d hd => hval d (List.mem_reverse.mp hd))
      dsimp only at htr
      simp only [List.reverse_reverse, List.append_nil] at htr
      generalize splitClusterMid.trimRev cand.reverse [] = tr at htr ⊢
      rcases tr with ⟨cl, trail⟩
      rcases htr with ⟨hct, hclv⟩
      refine ⟨?_, hclv⟩
      rw [← List.append_assoc, hct, hcat]
    · intro rev
      induction rev with
      | nil => intro midAcc _; simp [splitClusterMid.trimRev]
      | cons d revRest ih =>
        intro midAcc hrv
        dsimp only [splitClusterMid.trimRev]
        split
        · exact ⟨by simp [List.reverse_cons], fun x hx => hrv x (List.mem_reverse.mp hx)⟩
        · have hsub := ih (d :: midAcc) (fun x hx => hrv x (List.mem_cons_of_mem _ hx))
          simpa [List.reverse_cons, List.append_assoc] using hsub
  · intro l
    induction l with
    | nil => intro acc hacc; exact ⟨by simp [splitClusterMid.takeValid],
        fun d hd => hacc d (List.mem_reverse.mp hd)⟩
    | cons d rest ih =>
      intro acc hacc
      dsimp only [splitClusterMid.takeValid]
      split
      · rename_i hvd
        have hsub := ih (d :: acc) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h'
          · exact hvd
          · exact hacc x h'
        simpa [List.reverse_cons, List.append_assoc] using hsub
      · exact ⟨rfl, fun x hx => hacc x (List.mem_reverse.mp hx)⟩

private theorem validAnchorSelfElem_props {xb : XReg} {anchor : Int64} {d : Directive}
    (h : validAnchorSelfElem xb anchor d = true) :
    (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
  dsimp only [validAnchorSelfElem] at h
  cases hc : pairCand? d with
  | some c => have := pairCand_props hc; exact ⟨this.1, this.2.1⟩
  | none =>
    simp only [hc] at h
    cases halu : aluRW? d with
    | some p => exact aluRW_props halu
    | none => simp [halu] at h

private theorem pairAnchorSelf_props {orig out : List Directive}
    (h : pairAnchorSelf? orig = some out) :
    2 ≤ orig.length ∧ 1 ≤ out.length ∧
    (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∀ d ∈ out, ∃ i, d = .instr i) ∧
    (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true) := by
  dsimp only [pairAnchorSelf?] at h
  split at h
  · rename_i hlen
    cases orig with
    | nil => simp at hlen
    | cons d0 tail =>
      cases hrev : (d0 :: tail).reverse with
      | nil => simp at hrev
      | cons dLast initRev =>
        have horig_eq : d0 :: tail = initRev.reverse ++ [dLast] := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_cons] using this
        simp only [hrev] at h
        cases hc0 : oobCandBaseOff? d0 with
        | none => simp [hc0] at h
        | some p0 =>
          rcases p0 with ⟨xb0, o0⟩
          cases hcL : pairCand? dLast with
          | none => simp [hc0, hcL] at h
          | some cL =>
            cases cL with
            | store _ _ _ _ => simp [hc0, hcL] at h
            | load wLast dstLast bLast oLast =>
              cases dstLast with | low rLast _ =>
              cases rLast with
              | XZR => simp [hc0, hcL] at h
              | reg ra =>
                cases bLast with | low xb1 _ =>
                cases xb1 with
                | SP => simp [hc0, hcL] at h
                | reg xb =>
                  simp only [hc0, hcL] at h
                  split at h
                  · cases ha : clusterAnchorOff? xb (d0 :: tail) with
                    | none => simp [ha] at h
                    | some anchor =>
                      simp only [ha] at h
                      split at h
                      · rename_i hok
                        simp only [Bool.and_eq_true] at hok
                        split at h
                        · simp only [Option.some.injEq] at h; subst h
                          have hpL := pairCand_props hcL
                          have hinit : ∀ d ∈ initRev.reverse,
                              (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
                            intro d hd
                            have h2 := hok.2
                            dsimp only [pairAnchorSelfInitOk] at h2
                            split at h2
                            · exact validAnchorSelfElem_props (List.all_eq_true.mp h2 d hd)
                            · have hm := List.all_eq_true.mp h2 d hd
                              simp only [Bool.and_eq_true] at hm
                              exact validAnchorElem_props hm.1
                          have horig : ∀ d ∈ (d0 :: tail),
                              (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
                            intro d hd
                            rw [horig_eq] at hd
                            simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
                              or_false] at hd
                            rcases hd with hi | rfl
                            · exact hinit d hi
                            · exact ⟨hpL.1, hpL.2.1⟩
                          refine ⟨by omega, by simp, horig, ?_, ?_⟩
                          · intro d hd
                            rcases List.mem_cons.mp hd with rfl | hp
                            · exact ⟨_, rfl⟩
                            · refine pairLocal2_isInstr _ (fun x hx => ?_) d hp
                              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                              exact shiftAnchorDir_isInstr ra xb anchor (horig y hy).1
                          · intro hne
                            rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2
                        · cases h
                      · cases h
                  · cases h
  · cases h

private theorem pairAnchorKilledAux_props {pref : List Directive} {killDir : Directive}
    {tail out : List Directive} (h : pairAnchorKilledAux? pref killDir tail = some out)
    (htail : ∀ d ∈ tail, ∃ i, d = .instr i) :
    (∀ d ∈ pref, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∃ i, killDir = .instr i) ∧ isPairMidDir killDir = true ∧
    1 ≤ out.length ∧ (∀ d ∈ out, ∃ i, d = .instr i) := by
  dsimp only [pairAnchorKilledAux?] at h
  cases pref with
  | nil => simp at h
  | cons d0 rest =>
    cases hoob : oobCandBaseOff? d0 with
    | none => simp [hoob] at h
    | some p0 =>
      rcases p0 with ⟨xb, o0⟩
      simp only [hoob] at h
      split at h
      · cases h
      · rename_i anchor _
        have hsp := splitClusterMid_append xb anchor (d0 :: rest)
        generalize hcm : splitClusterMid xb anchor (d0 :: rest) = cm at h hsp
        rcases cm with ⟨cl, mid⟩
        rcases hsp with ⟨hcat, hclv⟩
        dsimp only at h
        split at h
        · split at h
          · cases h
          · rename_i ra hf
            have hpred := List.find?_some hf
            simp only [Bool.and_eq_true] at hpred
            have hkill := dirKillsReg_props hpred.1.1.2
            have hmid : ∀ d ∈ mid, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
              fun d hd => dirNoReadReg_props (List.all_eq_true.mp hpred.2 d hd)
            have hcl : ∀ d ∈ cl, (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
              fun d hd => validAnchorElem_props (hclv d hd)
            have hpref : ∀ d ∈ (d0 :: rest), (∃ i, d = .instr i) ∧ isPairMidDir d = true := by
              intro d hd
              rw [← hcat] at hd
              rcases List.mem_append.mp hd with hc | hm
              · exact hcl d hc
              · exact hmid d hm
            split at h
            · simp only [Option.some.injEq] at h; subst h
              refine ⟨hpref, hkill.1, hkill.2, by simp, ?_⟩
              intro d hd
              rcases List.mem_cons.mp hd with rfl | hr
              · exact ⟨_, rfl⟩
              · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with ((hp | hm) | rfl) | ht
                · refine pairLocal2_isInstr _ (fun x hx => ?_) d hp
                  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                  exact shiftAnchorDir_isInstr ra xb anchor (hcl y hy).1
                · exact (hmid d hm).1
                · exact hkill.1
                · exact htail d ht
            · cases h
        · cases h

private theorem pairAnchorKilled_props {orig out : List Directive}
    (h : pairAnchorKilled? orig = some out) :
    2 ≤ orig.length ∧ 1 ≤ out.length ∧
    (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∀ d ∈ out, ∃ i, d = .instr i) ∧
    (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true) := by
  dsimp only [pairAnchorKilled?] at h
  split at h
  · rename_i hlen
    cases hrev : orig.reverse with
    | nil => simp [hrev] at h
    | cons dLast pref1Rev =>
      have horig1 : orig = pref1Rev.reverse ++ [dLast] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_cons] using this
      simp only [hrev] at h
      split at h
      · rename_i hpc
        cases hcL : pairCand? dLast with
        | none => simp [hcL] at hpc
        | some cL =>
          have hpL := pairCand_props hcL
          split at h
          · rename_i out1 hprev
            simp only [Option.some.injEq] at h; subst h
            cases pref1Rev with
            | nil => simp at hprev
            | cons dKill pref2Rev =>
              have horig2 : orig = pref2Rev.reverse ++ [dKill, dLast] := by
                simpa [List.reverse_cons, List.append_assoc] using horig1
              dsimp only at hprev
              obtain ⟨hpr, hki, hkm, hlo, hout⟩ :=
                pairAnchorKilledAux_props hprev (fun d hd => by simp at hd; subst hd; exact hpL.1)
              refine ⟨by omega, hlo, ?_, hout, ?_⟩
              · intro d hd
                rw [horig2] at hd
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
                rcases hd with h2 | rfl | rfl
                · exact hpr d h2
                · exact ⟨hki, hkm⟩
                · exact ⟨hpL.1, hpL.2.1⟩
              · intro hne
                rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2
          · obtain ⟨hpr, _, _, hlo, hout⟩ :=
              pairAnchorKilledAux_props h (fun _ hx => by simp at hx)
            refine ⟨by omega, hlo, ?_, hout, ?_⟩
            · intro d hd
              rw [horig1] at hd
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with h1 | rfl
              · exact hpr d h1
              · exact ⟨hpL.1, hpL.2.1⟩
            · intro hne
              rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2
      · cases h
  · cases h

private theorem pairAnchorRev_props {orig out : List Directive}
    (h : pairAnchorRev? orig = some out) :
    2 ≤ orig.length ∧ 1 ≤ out.length ∧
    (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∀ d ∈ out, ∃ i, d = .instr i) ∧
    (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true) := by
  dsimp only [pairAnchorRev?] at h
  split at h
  · rename_i hlen
    cases orig with
    | nil => simp at hlen
    | cons d0 tail =>
      cases hrev : (d0 :: tail).reverse with
      | nil => simp at hrev
      | cons dLast initRev =>
        simp only [hrev] at h
        cases hbi : oobCandBaseOff? d0 with
        | none => simp [hbi] at h
        | some p0 =>
          rcases p0 with ⟨xb, o0⟩
          cases hcL : pairCand? dLast with
          | none => simp [hbi, hcL] at h
          | some cL =>
            simp only [hbi, hcL] at h
            cases ha : clusterAnchorOff? xb (d0 :: tail) with
            | none => simp [ha] at h
            | some anchor =>
              simp only [ha] at h
              split at h
              · rename_i hall
                split at h
                · simp only [Option.some.injEq] at h; subst h
                  have hpL := pairCand_props hcL
                  have horig : ∀ d ∈ (d0 :: tail),
                      (∃ i, d = .instr i) ∧ isPairMidDir d = true :=
                    fun d hd => validAnchorSelfElem_props (List.all_eq_true.mp hall d hd)
                  refine ⟨by omega, by simp, horig, ?_, ?_⟩
                  · intro d hd
                    rcases List.mem_cons.mp hd with rfl | hr
                    · exact ⟨_, rfl⟩
                    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with hp | rfl
                      · refine pairLocal2_isInstr _ (fun x hx => ?_) d hp
                        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                        exact shiftAnchorDir_isInstr xb xb anchor (horig y hy).1
                      · exact ⟨_, rfl⟩
                  · intro hne
                    rw [getLast_of_reverse_cons hrev hne]; exact hpL.2.2
                · cases h
              · cases h
  · cases h

theorem pairBlock_props {orig out : List Directive} (h : pairBlock? orig = some out) :
    2 ≤ orig.length ∧ 1 ≤ out.length ∧
    (∀ d ∈ orig, (∃ i, d = .instr i) ∧ isPairMidDir d = true) ∧
    (∀ d ∈ out, ∃ i, d = .instr i) ∧
    (∀ (hne : orig ≠ []), isPairMemDir (orig.getLast hne) = true) := by
  dsimp only [pairBlock?, pairAnchorCluster?] at h
  cases h1 : pairAnchorSelf? orig with
  | some p => simp only [h1, Option.some.injEq] at h; subst h; exact pairAnchorSelf_props h1
  | none =>
    simp only [h1] at h
    cases h2 : pairAnchorKilled? orig with
    | some p => simp only [h2, Option.some.injEq] at h; subst h; exact pairAnchorKilled_props h2
    | none =>
      simp only [h2] at h
      cases h3 : pairAnchorRev? orig with
      | some p => simp only [h3, Option.some.injEq] at h; subst h; exact pairAnchorRev_props h3
      | none =>
        simp only [h3] at h
        cases h4 : pairDupAddIdx? orig with
        | some p => simp only [h4, Option.some.injEq] at h; subst h; exact pairDupAddIdx_props h4
        | none =>
          simp only [h4] at h
          exact pairWindow_props h

/-- Extract the label name if a directive is `.label l`. -/
def dirLabelOf? : Directive → Option String
  | .label l => some l
  | _ => none

private theorem filterMap_dirLabel_nil_of_instrs {ds : List Directive}
    (h : ∀ d ∈ ds, ∃ i, d = .instr i) : ds.filterMap dirLabelOf? = [] := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨i, rfl⟩ := h d List.mem_cons_self
    simp only [List.filterMap_cons, dirLabelOf?]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem chunkList_filterMap_label (cs : List PairChunk) :
    (cs.flatMap PairChunk.out).filterMap dirLabelOf? =
      (cs.flatMap PairChunk.orig).filterMap dirLabelOf? := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.filterMap_append]
    cases c with
    | single d =>
      cases d <;> simp [PairChunk.out, PairChunk.orig, dirLabelOf?, ih]
    | paired d1 d2 dp h =>
      obtain ⟨⟨i1, rfl⟩, ⟨i2, rfl⟩, ⟨ip, rfl⟩⟩ := pairStep_isInstr h
      simp only [PairChunk.out, PairChunk.orig, List.filterMap_cons, List.filterMap_nil,
        dirLabelOf?, List.nil_append, ih]
    | paired3 d1 d2 d3 dp1 dp2 h =>
      obtain ⟨⟨i1, rfl⟩, ⟨i2, rfl⟩, ⟨i3, rfl⟩, ⟨ip1, rfl⟩, ⟨ip2, rfl⟩⟩ := pairStep3_isInstr h
      simp only [PairChunk.out, PairChunk.orig, List.filterMap_cons, List.filterMap_nil,
        dirLabelOf?, List.nil_append, ih]
    | block orig out h =>
      obtain ⟨_, _, horig, hout, _⟩ := pairBlock_props h
      simp only [PairChunk.out, PairChunk.orig,
        filterMap_dirLabel_nil_of_instrs (fun d hd => (horig d hd).1),
        filterMap_dirLabel_nil_of_instrs hout, List.nil_append, ih]

theorem pairDirs_filterMap_label (ds : List Directive) :
    (pairDirs ds).filterMap dirLabelOf? = ds.filterMap dirLabelOf? := by
  rw [← pairChunks_paired ds]
  have h1 := chunkList_filterMap_label (pairChunks ds)
  rw [pairChunks_orig ds] at h1
  exact h1

theorem label_mem_pairDirs_iff (ds : List Directive) (l : String) :
    Kraken.Directive.label l ∈ pairDirs ds ↔ Kraken.Directive.label l ∈ ds := by
  have h1 : Kraken.Directive.label l ∈ pairDirs ds ↔
      l ∈ (pairDirs ds).filterMap dirLabelOf? := by
    simp only [List.mem_filterMap, dirLabelOf?]
    constructor
    · intro hl; exact ⟨.label l, hl, rfl⟩
    · rintro ⟨d, hd, hdl⟩; cases d <;> simp_all
  have h2 : Kraken.Directive.label l ∈ ds ↔ l ∈ ds.filterMap dirLabelOf? := by
    simp only [List.mem_filterMap, dirLabelOf?]
    constructor
    · intro hl; exact ⟨.label l, hl, rfl⟩
    · rintro ⟨d, hd, hdl⟩; cases d <;> simp_all
  rw [h1, h2, pairDirs_filterMap_label ds]

private theorem filterMap_dirLabel_pos {xs : List Directive} {l : String} :
    0 < (xs.filterMap dirLabelOf?).count l ↔
      ∃ (k : Nat), xs[k]? = some (Kraken.Directive.label l) := by
  rw [List.count_pos_iff, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hdl⟩
    cases d with
    | label s =>
      simp only [dirLabelOf?, Option.some.injEq] at hdl; subst hdl
      exact List.getElem?_of_mem hd
    | _ => cases hdl
  · rintro ⟨k, hk⟩; exact ⟨.label l, List.mem_of_getElem? hk, rfl⟩

private theorem filterMap_dirLabel_ge2 {xs : List Directive} {i j : Nat} {l : String}
    (hi : xs[i]? = some (Kraken.Directive.label l))
    (hj : xs[j]? = some (Kraken.Directive.label l)) (hne : i ≠ j) :
    2 ≤ (xs.filterMap dirLabelOf?).count l := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; rcases hi with rfl
        have hpos := filterMap_dirLabel_pos.mpr ⟨j', hj⟩
        simp only [List.filterMap_cons, dirLabelOf?, List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; rcases hj with rfl
        have hpos := filterMap_dirLabel_pos.mpr ⟨i', hi⟩
        simp only [List.filterMap_cons, dirLabelOf?, List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        have := ih hi hj (fun h => hne (congrArg Nat.succ h))
        cases d <;> simp only [List.filterMap_cons, dirLabelOf?, List.count_cons] <;> omega

private theorem filterMap_dirLabel_le1 {xs : List Directive} {l : String}
    (hu : ∀ (i j : Nat), xs[i]? = some (Kraken.Directive.label l) →
      xs[j]? = some (Kraken.Directive.label l) → i = j) :
    (xs.filterMap dirLabelOf?).count l ≤ 1 := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    cases d with
    | label s =>
      by_cases hs : s = l
      · subst hs
        by_cases hnz : (ds.filterMap dirLabelOf?).count s = 0
        · simp [dirLabelOf?, hnz]
        · rcases filterMap_dirLabel_pos.mp (Nat.pos_of_ne_zero hnz) with ⟨k, hk⟩
          exact absurd (hu 0 (k + 1) rfl hk) (Nat.zero_ne_add_one k)
      · have ih' := ih fun i j hi hj => Nat.succ.inj (hu (i + 1) (j + 1) hi hj)
        simp [dirLabelOf?, List.count_cons, beq_false_of_ne hs, ih']
    | _ =>
      exact (by simpa [List.filterMap_cons, dirLabelOf?] using ih fun i j hi hj =>
        Nat.succ.inj (hu (i + 1) (j + 1) hi hj))

theorem pairDirs_labelsUnique (ds : List Directive)
    (hu : ∀ (i j : Nat) (l : String), ds[i]? = some (Kraken.Directive.label l) →
      ds[j]? = some (Kraken.Directive.label l) → i = j) :
    ∀ (i j : Nat) (l : String), (pairDirs ds)[i]? = some (Kraken.Directive.label l) →
      (pairDirs ds)[j]? = some (Kraken.Directive.label l) → i = j := by
  intro i j l hi hj
  by_cases hne : i = j
  · exact hne
  · have hge := filterMap_dirLabel_ge2 hi hj hne
    have hle := filterMap_dirLabel_le1 (l := l) fun i' j' hi' hj' => hu i' j' l hi' hj'
    rw [pairDirs_filterMap_label ds] at hge
    omega

end LeanQbe.T.Arm64
