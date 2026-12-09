/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
public import LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra

@[expose] public section

/-!
# Path-Keyed Mechanical `RMap` Builder & `QType` Bit-Range Introspector
  (`LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder`)

Introspects Quartz V2 `QType` values respecting `Transform.lean` / `FastLower.lean`'s exact
bit-packing conventions:
- `QType.bits w`: bits `0 .. w - 1` (LSB first)
- `QType.pair a b`: `b` LOW (`[0, b.size)`), `a` HIGH (`[b.size, b.size + a.size)`)
- `QType.struct _ fs`: head HIGH, tail LOW (last field starts at bit `0`)
- `QType.array elem len`: element `0` LOW (`[0, elem.size)`), element `len - 1` HIGH

Provides:
  - `pathBitRange`: `(ty : QType) → (path : List String) → Option (Nat × Nat)` returning `(lsb,
  width)`.
- `flattenLeafBitPaths`: `(ty : QType) → List (List String × Nat)` returning every leaf bit in exact
  LSB-first order (`0 .. ty.size - 1`).
  - `buildPermFromNetlistFlops` & `buildPermFromRules`: declarative `(quartzFieldPath, bitIdx) ↔
  netlistFlop`
  `RMap` builders that return `(perm : Array Nat, rm : RMap)` and enforce
  `WholeChipInfra.checkBijectivePermRMap rm ty.size == true` — eliminating fragile manual bit-offset
  arithmetic across `[S]` state regroupings and `Ways4`/`Pair2` → `.array` migrations.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz.Bao1x.Silicon.WholeChipInfra

/-! ## 1. `QType` Bit-Range & Leaf-Path Introspection -/

/-- Total bit-width of a `QStruct` field list. -/
def qstructSize : QStruct → Nat
  | [] => 0
  | (_, ft) :: rest => ft.size + qstructSize rest

/-- Locate `(lsbOffset, width)` of a named field inside a `QStruct` (head HIGH, tail LOW). -/
def structFieldRange (fieldName : String) : QStruct → Option (Nat × Nat)
  | [] => none
  | (fnm, ft) :: rest =>
    if fnm == fieldName then
      some (qstructSize rest, ft.size)
    else
      structFieldRange fieldName rest

/-- Locate the `(lsbOffset, width)` of a nested `QType` field path.
- For `.struct`, path segments are field names (head HIGH, tail LOW).
  - For `.array elem len`, path segments are decimal element indices `"0"` .. `"{len - 1}"` (elem
  `0` LOW).
- For `.pair a b`, path segments are `"fst"` (HIGH) or `"snd"` (LOW).
- Empty path `[]` returns `some (0, ty.size)`. -/
def pathBitRange (ty : QType) (path : List String) : Option (Nat × Nat) :=
  match path with
  | [] => some (0, ty.size)
  | seg :: rest =>
    match ty with
    | .struct _ fs =>
      let rec findField : QStruct → Option (Nat × Nat)
        | [] => none
        | (fnm, ft) :: tail =>
          if fnm == seg then
            let base := qstructSize tail
            match pathBitRange ft rest with
            | some (subOff, subW) => some (base + subOff, subW)
            | none => none
          else
            findField tail
      findField fs
    | .array elem len =>
      match seg.toNat? with
      | some idx =>
        if idx < len then
          let base := idx * elem.size
          match pathBitRange elem rest with
          | some (subOff, subW) => some (base + subOff, subW)
          | none => none
        else none
      | none => none
    | .pair a b =>
      if seg == "fst" then
        match pathBitRange a rest with
        | some (subOff, subW) => some (b.size + subOff, subW)
        | none => none
      else if seg == "snd" then
        pathBitRange b rest
      else none
    | .bits _ | .either _ _ => none

/-- Exact Gold bit index `lsb + bitIdx` for `(path, bitIdx)` inside `ty`, bounds-checked. -/
def pathBitIndex (ty : QType) (path : List String) (bitIdx : Nat) : Option Nat :=
  match pathBitRange ty path with
  | some (lsb, w) => if bitIdx < w then some (lsb + bitIdx) else none
  | none => none

/-- Parse a dotted/bracketed Quartz path string such as
`"aclkCore.mmu.tlbPtw.itlb.ways[3].tag.vpn1"`
into canonical path segments `["aclkCore", "mmu", "tlbPtw", "itlb", "ways", "3", "tag", "vpn1"]`. -/
def parsePathString (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  for part in s.splitOn "." do
    if part.isEmpty then continue
    if part.contains '[' then
      let segs := part.splitOn "["
      for seg in segs do
        if seg.isEmpty then continue
        let clean := if seg.endsWith "]" then String.ofList seg.toList.dropLast else seg
        if !clean.isEmpty then out := out.push clean
    else
      out := out.push part
  return out.toList

mutual
  /-- Flatten all leaf bit positions of `ty` into `(path, bitIdx)` in exact LSB-first order
  (`0 .. ty.size - 1`), matching `Transform.lean` / `FastLower.lean`. -/
  def flattenLeafBitPathsAux (pfxRev : List String) : QType → Array (List String × Nat)
    | .bits w =>
      let p := pfxRev.reverse
      (Array.range w).map fun b => (p, b)
    | .pair a b =>
      flattenLeafBitPathsAux ("snd" :: pfxRev) b ++
      flattenLeafBitPathsAux ("fst" :: pfxRev) a
    | .either a b =>
      let w := 1 + max a.size b.size
      let p := pfxRev.reverse
      (Array.range w).map fun k => (p, k)
    | .struct _ fs =>
      flattenStructLeafBitPathsAux pfxRev fs
    | .array elem len =>
      (Array.range len).foldl (fun acc i =>
        acc ++ flattenLeafBitPathsAux (toString i :: pfxRev) elem) #[]

  /-- Struct fields pack head-HIGH / tail-LOW, so LSB-first order traverses `fs` from tail to head.
  -/
  def flattenStructLeafBitPathsAux (pfxRev : List String) : QStruct → Array (List String × Nat)
    | [] => #[]
    | (fnm, ft) :: rest =>
      flattenStructLeafBitPathsAux pfxRev rest ++ flattenLeafBitPathsAux (fnm :: pfxRev) ft
end

/-- Flatten all leaf bit positions of `ty` as a `List (List String × Nat)` in exact LSB-first order.
-/
def flattenLeafBitPaths (ty : QType) : List (List String × Nat) :=
  (flattenLeafBitPathsAux [] ty).toList

/-- Flatten all leaf bit positions of `ty` as an `Array (List String × Nat)` in exact LSB-first
  order.
-/
def flattenLeafBitPathsArr (ty : QType) : Array (List String × Nat) :=
  flattenLeafBitPathsAux [] ty

/-- O(1) lookup table from `(leafPath, bitIdx)` to exact Gold bit index in `0 .. ty.size - 1`. -/
def buildPathBitIndexMap (ty : QType) : Std.HashMap (List String × Nat) Nat := Id.run do
  let arr := flattenLeafBitPathsArr ty
  let mut m : Std.HashMap (List String × Nat) Nat := {}
  for i in [0:arr.size] do
    m := m.insert arr[i]! i
  return m

/-- Select all bit indices `0 .. ty.size - 1` whose leaf path satisfies `pred`. -/
def selectPathBitIndices (ty : QType) (pred : List String → Bool) : Array Nat := Id.run do
  let arr := flattenLeafBitPathsArr ty
  let mut out : Array Nat := #[]
  for i in [0:arr.size] do
    if pred arr[i]!.1 then out := out.push i
  return out

/-- Return the exact contiguous Gold bit-index range `#[lsb, lsb + 1, ..., lsb + width - 1]` for
  `path`. -/
def selectPathRangeIndices (ty : QType) (path : List String) : Except String (Array Nat) :=
  match pathBitRange ty path with
  | some (lsb, w) => .ok ((Array.range w).map (lsb + ·))
  | none => .error s!"RMapBuilder.selectPathRangeIndices: unknown path {path} in QType"

/-! ## 2. Declarative Bijective `RMap` Builders (`Array Nat × RMap`) -/

/-- Build a verified bijective permutation `(perm : Array Nat, rm : RMap)` mapping each netlist flop
`i ∈ [0:netlistFlops.size]` via `resolve` to `(quartzFieldPath, bitIdx, inv)`.

Enforces:
1. `netlistFlops.size == ty.size`,
2. Every resolved `(path, bitIdx)` exists in `ty`,
3. `WholeChipInfra.verifyBijectivePermRMap rm ty.size allowInv` succeeds (so
   `checkBijectivePermRMap rm ty.size == true` is guaranteed). -/
def buildPermFromNetlistFlops {α : Type} (ty : QType) (netlistFlops : Array α)
    (resolve : α → Except String (List String × Nat × Bool))
    (allowInv : Bool := true) : Except String (Array Nat × RMap) := do
  let n := ty.size
  if netlistFlops.size != n then
    .error s!"RMapBuilder: netlist flop count {netlistFlops.size} != QType.size {n}"
  let idxMap := buildPathBitIndexMap ty
  let mut perm : Array Nat := Array.mkEmpty n
  let mut entries : Array RMapEntry := Array.mkEmpty n
  let mut i : Nat := 0
  for fl in netlistFlops do
    let (path, b, inv) ← resolve fl
    let some gIdx := idxMap.get? (path, b)
      | .error s!"RMapBuilder: flop #{i} mapped to unknown leaf ({path}, bit {b})"
    perm := perm.push gIdx
    entries := entries.push (.goldBit gIdx inv)
    i := i + 1
  let rm : RMap := { entries := entries, piConsts := [] }
  let _ ← verifyBijectivePermRMap rm n allowInv
  .ok (perm, rm)

/-- Declarative rule-list `RMap` builder mapping netlist flop names via ordered matcher rules. -/
def buildPermFromRules (ty : QType) (netlistNames : Array String)
    (rules : List (String → Option (List String × Nat × Bool)))
    (allowInv : Bool := true) : Except String (Array Nat × RMap) :=
  buildPermFromNetlistFlops ty netlistNames (fun nm =>
    match rules.findSome? (fun r => r nm) with
    | some hit => .ok hit
    | none => .error s!"RMapBuilder: no rule matched netlist flop `{nm}`") allowInv

/-! ## 3. Compile-Time Self-Tests (`#guard`) -/

section SelfTests

private abbrev TestSub : QType := .struct "TestSub"
  [ ("hi", .bits 3), ("lo", .bits 2) ]

private abbrev TestTop : QType := .struct "TestTop"
  [ ("head", TestSub)
  , ("arr", .array (.bits 2) 3)
  , ("tail", .pair (.bits 4) (.bits 1)) ]

-- Layout of `TestTop` (total 16 bits):
-- tail.snd: [0, 1)    tail.fst: [1, 5)
-- arr[0]:   [5, 7)    arr[1]:   [7, 9)    arr[2]: [9, 11)
-- head.lo:  [11, 13)  head.hi:  [13, 16)


end SelfTests

end LeanQbe.T.Examples.Quartz.Bao1x.Silicon.RMapBuilder

end
