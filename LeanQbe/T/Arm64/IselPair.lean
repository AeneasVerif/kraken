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

/-- Return `true` when `[o1, o1 + bytes w1)` and `[o2, o2 + bytes w2)` are disjoint mod `2^64`. -/
def offDisjoint (o1 : Int64) (w1 : RegWidth) (o2 : Int64) (w2 : RegWidth) : Bool :=
  let s1 := (regWidthScale w1).toNat
  let s2 := (regWidthScale w2).toNat
  let diff := (o2.toBitVec - o1.toBitVec).toNat
  decide (s1 ≤ diff ∧ diff + s2 ≤ 2 ^ 64)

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

/-- Linear pass replacing pairable `2 -> 1` and `3 -> 2` `STR`/`LDR` windows with `STP`/`LDP`. -/
def pairDirs : List Directive → List Directive
  | [] => []
  | [d] => [d]
  | [d1, d2] =>
    match pairStep? d1 d2 with
    | some dp => [dp]
    | none => [d1, d2]
  | d1 :: d2 :: d3 :: rest =>
    match pairStep? d1 d2 with
    | some dp => dp :: pairDirs (d3 :: rest)
    | none =>
      match pairStep3? d1 d2 d3 with
      | some (dp1, dp2) => dp1 :: dp2 :: pairDirs rest
      | none => d1 :: pairDirs (d2 :: d3 :: rest)

/-- Chunk witnessing whether directives stayed `.single`, fused `2 -> 1` (`.paired`), or
fused `3 -> 2` (`.paired3`). -/
inductive PairChunk where
  | single (d : Directive)
  | paired (d1 d2 dp : Directive) (h : pairStep? d1 d2 = some dp)
  | paired3 (d1 d2 d3 dp1 dp2 : Directive) (h : pairStep3? d1 d2 d3 = some (dp1, dp2))

/-- Original directive slice represented by a `PairChunk`. -/
def PairChunk.orig : PairChunk → List Directive
  | .single d => [d]
  | .paired d1 d2 _ _ => [d1, d2]
  | .paired3 d1 d2 d3 _ _ _ => [d1, d2, d3]

/-- Output directive slice produced by a `PairChunk`. -/
def PairChunk.out : PairChunk → List Directive
  | .single d => [d]
  | .paired _ _ dp _ => [dp]
  | .paired3 _ _ _ dp1 dp2 _ => [dp1, dp2]

/-- Decompose `ds` into chunks tracking exact alignment with `pairDirs ds`. -/
def pairChunks : List Directive → List PairChunk
  | [] => []
  | [d] => [.single d]
  | [d1, d2] =>
    match h : pairStep? d1 d2 with
    | some dp => [.paired d1 d2 dp h]
    | none => [.single d1, .single d2]
  | d1 :: d2 :: d3 :: rest =>
    match h : pairStep? d1 d2 with
    | some dp => .paired d1 d2 dp h :: pairChunks (d3 :: rest)
    | none =>
      match h3 : pairStep3? d1 d2 d3 with
      | some (dp1, dp2) => .paired3 d1 d2 d3 dp1 dp2 h3 :: pairChunks rest
      | none => .single d1 :: pairChunks (d2 :: d3 :: rest)

theorem pairChunks_orig (ds : List Directive) :
    (pairChunks ds).flatMap PairChunk.orig = ds := by
  match ds with
  | [] => rfl
  | [d] => rfl
  | [d1, d2] =>
    dsimp only [pairChunks]
    split <;> simp [PairChunk.orig]
  | d1 :: d2 :: d3 :: rest =>
    dsimp only [pairChunks]
    split
    · simp [PairChunk.orig, pairChunks_orig (d3 :: rest)]
    · split
      · simp [PairChunk.orig, pairChunks_orig rest]
      · simp [PairChunk.orig, pairChunks_orig (d2 :: d3 :: rest)]

theorem pairChunks_paired (ds : List Directive) :
    (pairChunks ds).flatMap PairChunk.out = pairDirs ds := by
  match ds with
  | [] => rfl
  | [d] => rfl
  | [d1, d2] =>
    dsimp only [pairChunks, pairDirs]
    split
    · rename_i h; simp [PairChunk.out, h]
    · rename_i h; simp [PairChunk.out, h]
  | d1 :: d2 :: d3 :: rest =>
    dsimp only [pairChunks, pairDirs]
    split
    · rename_i h
      simp [PairChunk.out, h, pairChunks_paired (d3 :: rest)]
    · rename_i h
      split
      · rename_i h3
        simp [PairChunk.out, h, h3, pairChunks_paired rest]
      · rename_i h3
        simp [PairChunk.out, h, h3, pairChunks_paired (d2 :: d3 :: rest)]

/-- True iff `d` can be a memory operand (`d1`/`d2` of `pairStep?` or `d1`/`d3` of `pairStep3?`). -/
def isPairMemDir : Directive → Bool
  | .instr ⟨.W32, .STR _ _⟩ | .instr ⟨.W64, .STR _ _⟩
  | .instr ⟨.W32, .LDR _ (.addr _)⟩ | .instr ⟨.W64, .LDR _ (.addr _)⟩ => true
  | _ => false

/-- True iff `d` can be the middle directive `d2` of `pairStep3?`. -/
def isPairMidDir : Directive → Bool
  | .instr ⟨.W64, .ADD_s (.low (.reg .X16) .W64) (.low (.reg _) .W64) _⟩
  | .instr ⟨.W64, .ADD_e (.low (.reg .X16) .W64) (.low (.reg _) .W64) (.ext _)⟩
  | .instr ⟨.W64, .MOVZ (.low (.reg _) .W64) (.int64 _) _⟩
  | .instr ⟨.W64, .MOVN (.low (.reg _) .W64) (.int64 _) _⟩
  | .instr ⟨.W64, .ORR_i (.low (.reg _) .W64) (.low .XZR .W64) (.int64 _)⟩ => true
  | d => isPairMemDir d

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

/-- Extract the label name if a directive is `.label l`. -/
def dirLabelOf? : Directive → Option String
  | .label l => some l
  | _ => none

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
