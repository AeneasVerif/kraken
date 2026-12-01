/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.AArch64.Syntax

/-!
# AArch64 Post-ISel Adjacent `STR`/`LDR` → `STP`/`LDP` Pairing (`IselPair`)

Pure syntax peephole over `List Directive` (`Kraken.Directive Instr ConstExpr`) combining adjacent
base+offset `STR`/`LDR` instructions (both 64-bit `.W64` `X` and 32-bit `.W32` `W`, with either
`Xn` or `SP` bases) into `.STP`/`.LDP`.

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

/-- Return `true` when two same-width `RegOrZr` operands name the same register (or both `XZR`). -/
def sameRegOrZr {w : RegWidth} (r1 r2 : RegOrZr w) : Bool :=
  decide (r1 = r2)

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

/-- Linear pass replacing pairable adjacent `STR`/`LDR` pairs with `STP`/`LDP`. -/
def pairDirs : List Directive → List Directive
  | [] => []
  | [d] => [d]
  | d1 :: d2 :: rest =>
    match pairStep? d1 d2 with
    | some dp => dp :: pairDirs rest
    | none => d1 :: pairDirs (d2 :: rest)

/-- Chunk witnessing whether a directive stayed `.single` or was fused into `.paired`. -/
inductive PairChunk where
  | single (d : Directive)
  | paired (d1 d2 dp : Directive) (h : pairStep? d1 d2 = some dp)

/-- Original directive slice represented by a `PairChunk`. -/
def PairChunk.orig : PairChunk → List Directive
  | .single d => [d]
  | .paired d1 d2 _ _ => [d1, d2]

/-- Output directive produced by a `PairChunk`. -/
def PairChunk.paired1 : PairChunk → Directive
  | .single d => d
  | .paired _ _ dp _ => dp

/-- Decompose `ds` into chunks tracking exact alignment with `pairDirs ds`. -/
def pairChunks : List Directive → List PairChunk
  | [] => []
  | [d] => [.single d]
  | d1 :: d2 :: rest =>
    match h : pairStep? d1 d2 with
    | some dp => .paired d1 d2 dp h :: pairChunks rest
    | none => .single d1 :: pairChunks (d2 :: rest)

theorem pairChunks_orig (ds : List Directive) :
    (pairChunks ds).flatMap PairChunk.orig = ds := by
  match ds with
  | [] => rfl
  | [d] => rfl
  | d1 :: d2 :: rest =>
    dsimp only [pairChunks]
    split
    · simp [PairChunk.orig, pairChunks_orig rest]
    · simp [PairChunk.orig, pairChunks_orig (d2 :: rest)]

theorem pairChunks_paired (ds : List Directive) :
    (pairChunks ds).map PairChunk.paired1 = pairDirs ds := by
  match ds with
  | [] => rfl
  | [d] => rfl
  | d1 :: d2 :: rest =>
    dsimp only [pairChunks, pairDirs]
    split
    · rename_i h
      simp [PairChunk.paired1, h, pairChunks_paired rest]
    · rename_i h
      simp [PairChunk.paired1, h, pairChunks_paired (d2 :: rest)]

private theorem mkUnindexedImm_of_unindexedImm {a : AddrExpr} {b : RegOrSp .W64} {o : Int64}
    (h : unindexedImm? a = some (b, o)) : a = mkUnindexedImm b o := by
  cases a with | mk base off =>
    cases off with
    | imm ia =>
      rcases ia with ⟨imm, idx⟩
      cases imm <;> cases idx <;> simp [unindexedImm?] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | reg _ => simp [unindexedImm?] at h

theorem pairCand_toDir {d : Directive} {c : PairCand} (h : pairCand? d = some c) :
    d = c.toDir := by
  revert h
  fun_cases pairCand? d
  all_goals
    intro h
    first
    | contradiction
    | (rename_i hImm; cases h; rw [mkUnindexedImm_of_unindexedImm hImm]; rfl)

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

theorem pairStep_not_label {d1 d2 dp : Directive} (h : pairStep? d1 d2 = some dp) (l : String) :
    d1 ≠ .label l ∧ d2 ≠ .label l ∧ dp ≠ .label l := by
  obtain ⟨⟨i1, rfl⟩, ⟨i2, rfl⟩, ⟨ip, rfl⟩⟩ := pairStep_isInstr h
  exact ⟨by simp, by simp, by simp⟩

/-- Extract the label name if a directive is `.label l`. -/
def dirLabelOf? : Directive → Option String
  | .label l => some l
  | _ => none

private theorem chunkList_filterMap_label (cs : List PairChunk) :
    (cs.map PairChunk.paired1).filterMap dirLabelOf? =
      (cs.flatMap PairChunk.orig).filterMap dirLabelOf? := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.filterMap_cons, List.flatMap_cons, List.filterMap_append]
    cases c with
    | single d =>
      cases d <;> simp [PairChunk.paired1, PairChunk.orig, dirLabelOf?, ih]
    | paired d1 d2 dp h =>
      obtain ⟨⟨i1, rfl⟩, ⟨i2, rfl⟩, ⟨ip, rfl⟩⟩ := pairStep_isInstr h
      simp [PairChunk.paired1, PairChunk.orig, dirLabelOf?, ih]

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

end LeanQbe.T.Arm64
