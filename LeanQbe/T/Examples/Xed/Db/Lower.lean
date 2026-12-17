/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.XedCore
public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex
public import LeanQbe.T.Examples.Xed.Spec.PatTokParser
public import LeanQbe.T.Examples.Xed.Spec.InstOpParser
public import LeanQbe.T.Examples.Xed.Db.Types
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# Intel XED Post-Parse Lowering & Count Reconciliation (`Db/Lower.lean`)

Pure total lowering `lowerDb : CompatMode → XedDb → Except String LoweredXedDb`
formalizing all 7 semantic rewrites from Intel XED `v2026.08.23` (§2.4):
1. `all-state.txt` macro expansion in `PATTERN` and `EMX_BROADCAST_*` in `OPERANDS`
2. `REG[lo-hi]` range expansion (`+24` decode forms, `+6` surviving encode forms)
3. 2-pass order-independent `UDELETE` filtering (`-16` decode forms)
4. Per-`ICLASS` max-`VERSION` filtering (`BSF` v1 / `WBINVD` v2: `-3` decode forms)
5. Decoder-skip (`DS`) field dropping (`NOREX2`, `SKIP_OSZ`, `NEED_SIB`, `ENC_DELETE`)
   and encoder `ENCDELETE` dropping (`-6` encode forms)
6. Stack (`XED_REG_STACKPUSH`/`STACKPOP`) & implicit `rFLAGS()` operand synthesis
7. Auto-`IFORM`, `oc2`/`xtype` fallback inference, and static `(space, mapNo, opcode?)`
   cell classification.

Also provides a pure list-based `lowerInstItemsShard` for fast `<= std3` kernel
`t_kernel_rfl` validation of T1 instruction slices without `HashMap` reduction overhead.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Db.Lower

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.PatTokParser
open LeanQbe.T.Examples.Xed.Db

-- ============================================================================
-- 1. Bit & Pattern Helper Functions
-- ============================================================================

/-- Convert `v` into an MSB-first fixed-width `List BitVal` of length `w`. -/
@[expose] public def natToBitVals (w v : Nat) : List BitVal :=
  match w with
  | 0 => []
  | k + 1 => natToBitVals k (v / 2) ++ [if v % 2 == 1 then .b1 else .b0]

/-- Convert an 8-bit constant `List BitVal` (no wildcards) to `some UInt8`. -/
@[expose] public def bitValsToByte? (bs : List BitVal) : Option UInt8 :=
  if bs.length != 8 then none
  else
    let rec go (acc : Nat) : List BitVal → Option UInt8
      | [] => some (UInt8.ofNat acc)
      | .b0 :: rest => go (acc * 2) rest
      | .b1 :: rest => go (acc * 2 + 1) rest
      | .wild _ :: _ => none
    go 0 bs

/-- Collect consecutive leading 8-bit constant `PatTok.bits` bytes from a pattern. -/
@[expose] public def leadingConstBytes : List PatTok → List UInt8
  | [] => []
  | .bits bs :: rest =>
    match bitValsToByte? bs with
    | some b => b :: leadingConstBytes rest
    | none => []
  | .guard .. :: rest => leadingConstBytes rest
  | .macro .. :: rest => leadingConstBytes rest
  | _ => []

/-- Extract static `(space, mapNo, opcode?)` cell classification from an expanded pattern. -/
@[expose] public def classifyFormCell (secNt : String) (pat : List PatTok) :
    XedSpace × Nat × Option UInt8 :=
  let findNumGuard (fld : String) : Option Nat :=
    pat.findSome? fun
      | .guard f .eq (.num v _) => if f == fld then some v else none
      | _ => none
  let space : XedSpace :=
    match findNumGuard "VEXVALID" with
    | some 1 => .vex
    | some 2 => .evex
    | some 3 => .xop
    | some 0 => .legacy
    | _ =>
      if secNt == "AVX_INSTRUCTIONS" then .vex
      else if secNt == "EVEX_INSTRUCTIONS" then .evex
      else if secNt == "XOP_INSTRUCTIONS" then .xop
      else .legacy
  let bytes := leadingConstBytes pat
  match space with
  | .vex | .evex | .xop =>
    let mapNo := (findNumGuard "MAP").getD 0
    (space, mapNo, bytes.head?)
  | .legacy =>
    match bytes with
    | (0x0F : UInt8) :: (0x38 : UInt8) :: opc :: _ => (.legacy, 2, some opc)
    | [(0x0F : UInt8), (0x38 : UInt8)] => (.legacy, 2, none)
    | (0x0F : UInt8) :: (0x3A : UInt8) :: opc :: _ => (.legacy, 3, some opc)
    | [(0x0F : UInt8), (0x3A : UInt8)] => (.legacy, 3, none)
    | (0x0F : UInt8) :: opc :: _ => (.legacy, 1, some opc)
    | [(0x0F : UInt8)] => (.legacy, 1, none)
    | opc :: _ => (.legacy, 0, some opc)
    | [] => (.legacy, 0, none)

-- ============================================================================
-- 2. Rewrite 1: `all-state.txt` Macro Expansion (Pattern & `EMX_BROADCAST_*`)
-- ============================================================================

/-- Parse all `all-state.txt` macro RHS token lists into `List PatTok`. -/
@[expose] public def buildStateMap (macros : Array StateMacro) :
    Except String (Std.HashMap String (List PatTok)) := do
  let mut mp : Std.HashMap String (List PatTok) := {}
  for m in macros do
    let toks ← m.tokens.mapM parsePatTok
    mp := mp.insert m.name toks
  .ok mp

/-- Expand whole-token state macros in a `PATTERN:` token list (single pass). -/
@[expose] public def expandPatternMacros (stateMap : Std.HashMap String (List PatTok))
    (pat : List PatTok) : List PatTok :=
  pat.flatMap fun tok =>
    match tok with
    | .macro nm =>
      match stateMap.get? nm with
      | some exp => exp
      | none => [tok]
    | other => [other]

/-- Expand `EMX_BROADCAST_*` bare state tokens in `OPERANDS:` into `BCAST=<n>:r:SUPP`. -/
@[expose] public def expandOperandMacros (stateMap : Std.HashMap String (List PatTok))
    (ops : List OpSpec) : List OpSpec :=
  ops.map fun op =>
    if op.rw.isNone && op.rhs == .bare then
      match stateMap.get? op.lhs with
      | some [.guard fld .eq (.num n _)] =>
        { op with lhs := fld, rhs := .imm n, rw := some .r, vis := .supp }
      | _ => op
    else op

-- ============================================================================
-- 3. Rewrite 2: `REG[lo-hi]` Range Expansion
-- ============================================================================

/-- Check whether a pattern contains any `PatTok.range`. -/
@[expose] public def hasRangeTok (pat : List PatTok) : Bool :=
  pat.any fun | .range .. => true | _ => false

/-- Expand all `PatTok.range f lo hi` tokens in a pattern (cartesian expansion). -/
@[expose] public def expandRanges : List PatTok → List (List PatTok)
  | [] => [[]]
  | .range f lo hi :: rest =>
    let tails := expandRanges rest
    let vals :=
      if lo ≤ hi then List.range (hi - lo + 1) |>.map (· + lo) else []
    vals.flatMap fun v =>
      let cap := PatTok.capture f (natToBitVals 3 v)
      tails.map fun tl => cap :: tl
  | tok :: rest =>
    (expandRanges rest).map (tok :: ·)

-- ============================================================================
-- 4. Rewrite 5: `DS` Field Stripping & `ENCDELETE` Detection
-- ============================================================================

/-- True iff a pattern marks `ENCDELETE` (either `.encDelete` or `ENC_DELETE=1`). -/
@[expose] public def hasEncDelete (pat : List PatTok) : Bool :=
  pat.any fun
    | .encDelete => true
    | .guard f .eq (.num 1 _) => f == "ENC_DELETE"
    | .macro nm => nm == "ENCDELETE"
    | _ => false

/-- Strip decoder-skip (`DS`) field guards and `ENCDELETE` tokens from decoder patterns. -/
@[expose] public def stripDecSkipToks (dsFields : Std.HashSet String)
    (pat : List PatTok) : List PatTok :=
  pat.filter fun
    | .encDelete => false
    | .guard f _ _ => !dsFields.contains f
    | _ => true

-- ============================================================================
-- 5. Rewrite 6 & 7: Stack / `rFLAGS()` Synthesis & `oc2`/`xtype`/Auto-`IFORM`
-- ============================================================================

/-- Synthesize implicit `rFLAGS()` operand and stack attributes when omitted. -/
@[expose] public def synthImplicitOps (b : InstBlock) (ops : List OpSpec) :
    List OpSpec × List String :=
  let hasStackPush := ops.any fun o => o.rhs == .reg "STACKPUSH"
  let hasStackPop := ops.any fun o => o.rhs == .reg "STACKPOP"
  let attrs1 :=
    if hasStackPush && !b.attributes.contains "STACKPUSH" then
      b.attributes ++ ["STACKPUSH"]
    else b.attributes
  let attrs2 :=
    if hasStackPop && !attrs1.contains "STACKPOP" then
      attrs1 ++ ["STACKPOP"]
    else attrs1
  let hasFlagsOp := ops.any fun o =>
    o.rhs == .nt "rFLAGS" || o.rhs == .reg "FLAGS" || o.rhs == .reg "EFLAGS" ||
    o.rhs == .reg "RFLAGS"
  let ops' :=
    if !b.flags.isEmpty && !hasFlagsOp then
      let allReadOnly := b.flags.all (·.mode == "READONLY")
      let hasTst := b.flags.any fun fc => fc.flags.any (·.2 == .tst)
      let rwMode := if allReadOnly then OpRw.r else if hasTst then OpRw.rw else OpRw.w
      let idx := (ops.filter fun o => o.lhs.startsWith "REG").length
      ops ++
        [{ lhs := s!"REG{idx}"
         , rhs := .nt "rFLAGS"
         , rw := some rwMode
         , vis := .supp
         , oc2 := none
         , xtype := none
         , txtCvt := none
         , multiReg := none }]
    else ops
  (ops', attrs2)

/-- Infer missing `oc2` via `all-extra-widths.txt` and missing `xtype` via `all-widths.txt`. -/
@[expose] public def inferOpWidths
    (ntWidths regWidths : Std.HashMap String String)
    (widthXtype : Std.HashMap String String)
    (ops : List OpSpec) : List OpSpec :=
  ops.map fun op =>
    let oc2' :=
      match op.oc2 with
      | some w => some w
      | none =>
        match op.rhs with
        | .nt nm => ntWidths.get? nm
        | .reg nm => regWidths.get? ("XED_REG_" ++ nm)
        | .imm _ => none
        | .bare => none
    let xtype' :=
      match op.xtype with
      | some x => some x
      | none => oc2'.bind widthXtype.get?
    { op with oc2 := oc2', xtype := xtype' }

/-- Compute canonical `iform` name (uses explicit `IFORM:` when present, else auto-generates). -/
@[expose] public def resolveIformName (iclass : String) (f : InstForm) (formIdx : Nat) : String :=
  match f.iform with
  | some s => s
  | none =>
    if formIdx == 0 then iclass else s!"{iclass}_{formIdx}"

-- ============================================================================
-- 6. Full Database Lowering (`lowerDb`) & Exact Count Reconciliation
-- ============================================================================

/-- Build lookup maps for `all-extra-widths.txt` and `all-widths.txt`. -/
@[expose] public def buildWidthMaps (widths : Array WidthDecl)
    (extraWidths : Array ExtraWidthDecl) :
    Std.HashMap String String × Std.HashMap String String × Std.HashMap String String :=
  let ntW := extraWidths.foldl (init := {}) fun mp ew =>
    if ew.kind == .nt then mp.insert ew.name ew.width else mp
  let regW := extraWidths.foldl (init := {}) fun mp ew =>
    if ew.kind == .reg then mp.insert ew.name ew.width else mp
  let wXt := widths.foldl (init := {}) fun mp w => mp.insert w.name w.xtype
  (ntW, regW, wXt)

/-- Build set of decoder-skip (`DS`) field names from `all-fields.txt`. -/
@[expose] public def buildDsFieldSet (fields : Array FieldDecl) : Std.HashSet String :=
  fields.foldl (init := {}) fun s f =>
    if f.decIo == .ds then s.insert f.name else s

/-- Filter blocks by `UDELETE` set and per-`ICLASS` max `VERSION`. -/
@[expose] public def filterBlocksByUdelAndVersion (blocks : Array InstBlock)
    (udels : Array String) (applyUdel applyVer : Bool) :
    Array InstBlock × Nat × Nat :=
  let udelSet : Std.HashSet String := udels.foldl (init := {}) fun s u => s.insert u
  let (afterUdel, udelDrop) :=
    if !applyUdel then (blocks, 0)
    else
      blocks.foldl (init := (#[], 0)) fun (acc, drop) b =>
        match b.uname with
        | some u =>
          if udelSet.contains u then (acc, drop + b.forms.length)
          else (acc.push b, drop)
        | none => (acc.push b, drop)
  let maxVer : Std.HashMap String Nat :=
    afterUdel.foldl (init := {}) fun mp b =>
      let cur := (mp.get? b.iclass).getD 0
      if b.version > cur then mp.insert b.iclass b.version else mp
  let (afterVer, verDrop) :=
    if !applyVer then (afterUdel, 0)
    else
      afterUdel.foldl (init := (#[], 0)) fun (acc, drop) b =>
        let mv := (maxVer.get? b.iclass).getD 0
        if b.version < mv then (acc, drop + b.forms.length)
        else (acc.push b, drop)
  (afterVer, udelDrop, verDrop)

/-- Lower a filtered array of `InstBlock`s into `Array LoweredForm`. -/
@[expose] public def lowerBlocks (isEnc : Bool)
    (stateMap : Std.HashMap String (List PatTok))
    (dsFields : Std.HashSet String)
    (ntW regW wXt : Std.HashMap String String)
    (blocks : Array InstBlock) : Array LoweredForm × Nat × Nat := Id.run do
  let mut out : Array LoweredForm := #[]
  let mut encDelDropped : Nat := 0
  let mut rangeAdded : Nat := 0
  let mut nextId : Nat := 1
  for b in blocks do
    let isaSet := b.isaSet.getD b.extension
    let mut localIdx : Nat := 0
    for f in b.forms do
      let pat0 := expandPatternMacros stateMap f.pattern
      if isEnc && hasEncDelete pat0 then
        encDelDropped := encDelDropped + 1
      else
        let pat1 := if isEnc then pat0 else stripDecSkipToks dsFields pat0
        let ops0 := expandOperandMacros stateMap f.operands
        let (ops1, attrs1) := synthImplicitOps b ops0
        let ops2 := inferOpWidths ntW regW wXt ops1
        let expandedPats := expandRanges pat1
        if expandedPats.length > 1 then
          rangeAdded := rangeAdded + (expandedPats.length - 1)
        for ep in expandedPats do
          let (space, mapNo, opc?) := classifyFormCell b.sectionNt ep
          let iform := resolveIformName b.iclass f localIdx
          out := out.push
            { formId := nextId
            , sectionNt := b.sectionNt
            , iclass := b.iclass
            , iform := iform
            , category := b.category
            , extension := b.extension
            , isaSet := isaSet
            , cpl := b.cpl
            , attributes := attrs1
            , exceptions := b.exceptions
            , flags := b.flags
            , uname := b.uname
            , version := b.version
            , realOpcode := b.realOpcode
            , pattern := ep
            , operands := ops2
            , space := space
            , mapNo := mapNo
            , opcode? := opc? }
          nextId := nextId + 1
          localIdx := localIdx + 1
  return (out, encDelDropped, rangeAdded)

/-- Pure total lowering of a complete parsed `XedDb` into `LoweredXedDb` (§2.4). -/
@[expose] public def lowerDb (compat : CompatMode) (raw : XedDb)
    (enc2Blocks : Array InstBlock := #[]) : Except String LoweredXedDb := do
  let stateMap ← buildStateMap raw.state
  let dsFields := buildDsFieldSet raw.fields
  let (ntW, regW, wXt) := buildWidthMaps raw.widths raw.extraWidths
  let rawDecForms := raw.decInsts.foldl (fun n b => n + b.forms.length) 0
  let rawEncForms := raw.encInsts.foldl (fun n b => n + b.forms.length) 0
  let rawEnc2Forms := enc2Blocks.foldl (fun n b => n + b.forms.length) 0
  -- Decode lowering (always applies UDELETE + VERSION + REG[lo-hi] expansion + DS strip)
  let (decBlks, udelDropDec, verDropDec) :=
    filterBlocksByUdelAndVersion raw.decInsts raw.decUDel true true
  let (decForms, _, rangeAddedDec) :=
    lowerBlocks false stateMap dsFields ntW regW wXt decBlks
  -- Encode lowering: compat.ignoreEncVersion = true matches upstream `read-encfile.py` (11,013)
  let (encBlksCompat, _, _) :=
    filterBlocksByUdelAndVersion raw.encInsts raw.encUDel
      (!compat.ignoreEncVersion) (!compat.ignoreEncVersion)
  let (encForms, encDelDrop, encRangeAdded) :=
    lowerBlocks true stateMap dsFields ntW regW wXt encBlksCompat
  -- Also compute strict encode form count (UDELETE + VERSION applied) for reconciliation
  let (encBlksStrict, _, _) :=
    filterBlocksByUdelAndVersion raw.encInsts raw.encUDel true true
  let (encStrictForms, _, _) :=
    lowerBlocks true stateMap dsFields ntW regW wXt encBlksStrict
  -- Enc2 lowering (empty in default v2026.08.23 build)
  let (enc2Forms, _, _) :=
    lowerBlocks true stateMap dsFields ntW regW wXt enc2Blocks
  let readXedDbCount := rawDecForms - udelDropDec - verDropDec
  let generatorDecCount := decForms.size
  let counts : LowerCounts :=
    { rawDecBlocks := raw.decInsts.size
    , rawDecForms := rawDecForms
    , rawEncBlocks := raw.encInsts.size
    , rawEncForms := rawEncForms
    , rawEnc2Blocks := enc2Blocks.size
    , rawEnc2Forms := rawEnc2Forms
    , udeleteDroppedDec := udelDropDec
    , versionDroppedDec := verDropDec
    , rangeExpandedDec := rangeAddedDec
    , readXedDbCount := readXedDbCount
    , generatorDecCount := generatorDecCount
    , generatorTableNodes := generatorDecCount + 1
    , encDeleteDropped := encDelDrop
    , encRangeExpanded := encRangeAdded
    , encFormsCount := encForms.size
    , encStrictFormsCount := encStrictForms.size }
  .ok
    { fields := raw.fields
    , registers := raw.registers
    , widths := raw.widths
    , extraWidths := raw.extraWidths
    , elemTypes := raw.elemTypes
    , maps := raw.maps
    , state := raw.state
    , convTables := raw.convTables
    , ptrNames := raw.ptrNames
    , chips := raw.chips
    , cpuid := raw.cpuid
    , decSpine := raw.decSpine
    , decNts := raw.decNts
    , encDecNts := raw.encDecNts
    , encNts := raw.encNts
    , encSeqs := raw.encSeqs
    , decForms := decForms
    , encForms := encForms
    , enc2Forms := enc2Forms
    , counts := counts
    , compat := compat }

-- ============================================================================
-- 7. Pure List-Based Shard Lowering (Fast Kernel `t_kernel_rfl` Reduction)
-- ============================================================================

/-- Pure list lookup of a state macro (no `HashMap`, directly kernel-reducible). -/
@[expose] public def lookupStateList (macros : List (String × List PatTok))
    (nm : String) : Option (List PatTok) :=
  match macros with
  | [] => none
  | (k, v) :: rest => if k == nm then some v else lookupStateList rest nm

/-- Pure list-based lowering of a small `InstItem` shard for `T1` kernel `rfl` tests. -/
@[expose] public def lowerInstShard (macros : List (String × List PatTok))
    (dsFields : List String) (items : List InstItem) : LoweredXedDb :=
  let udels := items.filterMap fun | .udelete u => some u | .block _ => none
  let blocks := items.filterMap fun
    | .block b =>
      match b.uname with
      | some u => if udels.contains u then none else some b
      | none => some b
    | .udelete _ => none
  let forms :=
    let rec goBlocks (nextId : Nat) : List InstBlock → List LoweredForm
      | [] => []
      | b :: bs =>
        let isaSet := b.isaSet.getD b.extension
        let rec goForms (nid idx : Nat) : List InstForm → Nat × List LoweredForm
          | [] => (nid, [])
          | f :: fs =>
            let pat0 := f.pattern.flatMap fun tok =>
              match tok with
              | .macro nm => (lookupStateList macros nm).getD [tok]
              | other => [other]
            let pat1 := pat0.filter fun
              | .encDelete => false
              | .guard fld _ _ => !dsFields.contains fld
              | _ => true
            let ops0 := f.operands.map fun op =>
              if op.rw.isNone && op.rhs == .bare then
                match lookupStateList macros op.lhs with
                | some [.guard fld .eq (.num n _)] =>
                  { op with lhs := fld, rhs := .imm n, rw := some .r, vis := .supp }
                | _ => op
              else op
            let (ops1, attrs1) := synthImplicitOps b ops0
            let eps := expandRanges pat1
            let rec goExp (id0 i0 : Nat) : List (List PatTok) → Nat × List LoweredForm
              | [] => (id0, [])
              | ep :: rest =>
                let (sp, mp, opc?) := classifyFormCell b.sectionNt ep
                let lf : LoweredForm :=
                  { formId := id0
                  , sectionNt := b.sectionNt
                  , iclass := b.iclass
                  , iform := resolveIformName b.iclass f i0
                  , category := b.category
                  , extension := b.extension
                  , isaSet := isaSet
                  , cpl := b.cpl
                  , attributes := attrs1
                  , exceptions := b.exceptions
                  , flags := b.flags
                  , uname := b.uname
                  , version := b.version
                  , realOpcode := b.realOpcode
                  , pattern := ep
                  , operands := ops1
                  , space := sp
                  , mapNo := mp
                  , opcode? := opc? }
                let (id1, tl) := goExp (id0 + 1) (i0 + 1) rest
                (id1, lf :: tl)
            let (nid', headForms) := goExp nid idx eps
            let (nid'', tailForms) := goForms nid' (idx + eps.length) fs
            (nid'', headForms ++ tailForms)
        let (nextId', bf) := goForms nextId 0 b.forms
        bf ++ goBlocks nextId' bs
    (goBlocks 1 blocks).toArray
  let cnt : LowerCounts :=
    { rawDecBlocks := blocks.length
    , rawDecForms := forms.size
    , rawEncBlocks := 0
    , rawEncForms := 0
    , rawEnc2Blocks := 0
    , rawEnc2Forms := 0
    , udeleteDroppedDec := 0
    , versionDroppedDec := 0
    , rangeExpandedDec := 0
    , readXedDbCount := forms.size
    , generatorDecCount := forms.size
    , generatorTableNodes := forms.size + 1
    , encDeleteDropped := 0
    , encRangeExpanded := 0
    , encFormsCount := 0
    , encStrictFormsCount := 0 }
  { fields := #[]
  , registers := #[]
  , widths := #[]
  , extraWidths := #[]
  , elemTypes := #[]
  , maps := #[]
  , state := #[]
  , convTables := #[]
  , ptrNames := #[]
  , chips := #[]
  , cpuid := #[]
  , decSpine := { retType := none, name := "ISA", isEnc := false, rules := [] }
  , decNts := #[]
  , encDecNts := #[]
  , encNts := #[]
  , encSeqs := #[]
  , decForms := forms
  , encForms := #[]
  , enc2Forms := #[]
  , counts := cnt
  , compat := {} }

-- ============================================================================
-- 8. Bridge from Shared `XedCore.XedForm` & Verbatim Block Text to `LoweredXedDb`
-- ============================================================================

/-- Translate a flat `XedCore.XedPatTok` (`parseXedBlock`) into `Spec.PatTok`. -/
@[expose] public def lowerXedPatTok : LeanQbe.T.XedCore.XedPatTok → PatTok
  | .bits bs => .bits (bs.map LeanQbe.T.XedCore.XedBitVal.toBitVal)
  | .capture fld bs => .capture fld (bs.map LeanQbe.T.XedCore.XedBitVal.toBitVal)
  | .guard fld op val => .guard fld op (.num val none)
  | .nt nm => .ntCall nm none

/-- Translate an `XedCore.XedOpSpec` RHS string (`GPRv_R()`, `XED_REG_AL`, ...) into `OpRhs`. -/
@[expose] public def lowerXedOpRhs (s : String) : OpRhs :=
  if s.isEmpty then .bare
  else
    match Lex.stripSuffixStr "()" s with
    | some nt => if nt.isEmpty then .bare else .nt nt
    | none =>
      match Lex.stripPrefixStr "XED_REG_" s with
      | some reg => .reg reg
      | none => .reg s

/-- Translate a flat `XedCore.XedOpSpec` (`parseXedBlock`) into `Spec.OpSpec`. -/
@[expose] public def lowerXedOpSpec (o : LeanQbe.T.XedCore.XedOpSpec) : OpSpec :=
  { lhs := o.lhs
  , rhs := lowerXedOpRhs o.rhs
  , rw := InstOpParser.parseOpRw? o.rw
  , vis := (InstOpParser.parseOpVis? o.vis).getD .expl
  , oc2 := if o.width.isEmpty then none else some o.width
  , xtype := none
  , txtCvt := none
  , multiReg := none }

/-- Lower a single `XedCore.XedForm` (`AsmV2.XedForm`) into a `LoweredForm`. -/
@[expose] public def lowerXedForm (formId : Nat) (f : LeanQbe.T.XedCore.XedForm) :
    LoweredForm :=
  let pat := f.pattern.map lowerXedPatTok
  { formId := formId
  , sectionNt :=
      match f.space with
      | .vex => "AVX_INSTRUCTIONS"
      | .evex => "EVEX_INSTRUCTIONS"
      | .xop => "XOP_INSTRUCTIONS"
      | .legacy => "INSTRUCTIONS"
  , iclass := f.iclass
  , iform := if f.iform.isEmpty then f.iclass else f.iform
  , category := "SUBSET"
  , extension := "BASE"
  , isaSet := "X64"
  , cpl := 3
  , attributes := []
  , exceptions := none
  , flags := []
  , uname := if f.uname.isEmpty then none else some f.uname
  , version := 0
  , realOpcode := true
  , pattern := pat
  , operands := f.operands.map lowerXedOpSpec
  , space := f.space
  , mapNo := f.mapNo
  , opcode? := (leadingConstBytes pat).head? }

/-- Package a list of `XedCore.XedForm`s into a standalone `LoweredXedDb` shard. -/
@[expose] public def lowerXedFormsDb (forms : List LeanQbe.T.XedCore.XedForm) : LoweredXedDb :=
  let rec numberForms (nextId : Nat) : List LeanQbe.T.XedCore.XedForm → List LoweredForm
    | [] => []
    | f :: rest => lowerXedForm nextId f :: numberForms (nextId + 1) rest
  let decArr := (numberForms 1 forms).toArray
  let cnt : LowerCounts :=
    { rawDecBlocks := decArr.size
    , rawDecForms := decArr.size
    , rawEncBlocks := 0
    , rawEncForms := 0
    , rawEnc2Blocks := 0
    , rawEnc2Forms := 0
    , udeleteDroppedDec := 0
    , versionDroppedDec := 0
    , rangeExpandedDec := 0
    , readXedDbCount := decArr.size
    , generatorDecCount := decArr.size
    , generatorTableNodes := decArr.size + 1
    , encDeleteDropped := 0
    , encRangeExpanded := 0
    , encFormsCount := 0
    , encStrictFormsCount := 0 }
  { fields := #[]
  , registers := #[]
  , widths := #[]
  , extraWidths := #[]
  , elemTypes := #[]
  , maps := #[]
  , state := #[]
  , convTables := #[]
  , ptrNames := #[]
  , chips := #[]
  , cpuid := #[]
  , decSpine := { retType := none, name := "ISA", isEnc := false, rules := [] }
  , decNts := #[]
  , encDecNts := #[]
  , encNts := #[]
  , encSeqs := #[]
  , decForms := decArr
  , encForms := #[]
  , enc2Forms := #[]
  , counts := cnt
  , compat := {} }

/-- Parse and lower verbatim `(iclass, blockText)` entries (the exact schema of
`XedSubsetText.xedSubsetBlocks`) via `XedCore.parseXedBlock` into a `LoweredXedDb`. -/
@[expose] public def lowerXedBlockStrings (blocks : List (String × String)) :
    Except String LoweredXedDb := do
  let rec go : List (String × String) → Except String (List LeanQbe.T.XedCore.XedForm)
    | [] => .ok []
    | (_, raw) :: rest => do
      let fs ← LeanQbe.T.XedCore.parseXedBlock raw
      let tl ← go rest
      .ok (fs ++ tl)
  let forms ← go blocks
  .ok (lowerXedFormsDb forms)

end LeanQbe.T.Examples.Xed.Db.Lower
