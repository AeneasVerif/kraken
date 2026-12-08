/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Slice
public import LeanQbe.T.Logic.Rep.FrameCalcTactics
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public meta import LeanQbe.T.Logic.Rep.Core
public meta import LeanQbe.T.Logic.Rep.Slice
public meta import LeanQbe.T.Logic.Rep.FrameCalcTactics
public meta import Lean.Elab.Command

/-!
# `c0_rep_of_record!`: Zero-Boilerplate `BytesRep` & `FrameCalc` Synthesis (`Logic.Rep.RecordElab`)

Opt-in command elaborator generating `BytesRep S`, `Rep S`, register codecs (`toReg`/`fromReg`,
`toRegs`/`fromRegs`), and `@[framecalc]` framing rules for any structure `S` emitted by
`c0_record_bytes!` or `cpp0_record_bytes!`, across all three C++0 ABI classes:
* `.regHandle (.bits w)` (`sizeof ∈ {1, 2, 4, 8}`, single-field or packed multi-field).
* `.sroa ts` (`1 ≤ |ts| ≤ 7` flattened scalar/regHandle registers, including nested structs).
* `.memOnly` (`> 8B` array-bearing, union, bitfield, or `> 7`-field aggregates).

Named `*Elab.lean` per M3 and placed under `LeanQbe/T/Logic/Rep/` with zero `Frontend/C0` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Rep

open Lean Elab Command Meta

private meta def qIdent (s : String) : String := s!"«{s}»"

private meta def elabRepCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_rep_of_record!>" with
  | .ok stx => elabCommand stx
  | .error err => throwError "c0_rep_of_record!: generated code failed to parse: {err}\n{src}"

/-- One flattened SROA register leaf extracted from a record structure. -/
private meta structure SroaLeaf where
  bits    : Nat
  projSrc : String → String
  deriving Inhabited

/-- Analyzed field slot of a `c0_record_bytes!` structure. -/
private meta structure AnalyzedSlot where
  fieldName   : String
  isPad       : Bool
  isBitfield  : Bool
  isArray     : Bool
  isSubStruct : Bool
  subSize     : Nat
  align       : Nat
  scalarBits? : Option Nat
  sroaLeaves? : Option (List SroaLeaf)
  rebuildSrc? : Option (Nat → (Nat × String))
  deriving Inhabited

/-- Inferred layout & C++0 ABI classification for a `c0_record_bytes!` structure. -/
private meta inductive InferredAbi
  | regHandle (bits : Nat) (singleField? : Option String)
  | sroa (leaves : List SroaLeaf) (unpaddedRebuilder? : Option (List (String × String)))
  | memOnly

private meta structure AnalyzedRecord where
  sName     : Name
  shortQ    : String
  isPub     : Bool
  totalSize : Nat
  align     : Nat
  hasPad    : Bool
  abi       : InferredAbi

private meta def lookupStructSizeof? (sName : Name) : MetaM (Option Nat) := do
  let szName := sName ++ `sizeof
  unless (← getEnv).contains szName do return none
  let e ← whnf (mkConst szName)
  return FC.natLit? e

private meta def tupProjAt (varNm : String) : Nat → String
  | 0 => s!"{varNm}.1"
  | k + 1 => tupProjAt s!"{varNm}.2" k

private meta partial def analyzeRecordType (sName : Name) (fuel : Nat := 16) :
    MetaM AnalyzedRecord := do
  if fuel == 0 then
    throwError "c0_rep_of_record!: nested struct depth limit exceeded at '{sName}'"
  let env ← getEnv
  unless isStructure env sName do
    throwError "c0_rep_of_record!: '{sName}' is not a structure"
  let some totalSize ← lookupStructSizeof? sName
    | throwError "c0_rep_of_record!: '{sName}.sizeof' not found (run c0_record_bytes! first)"
  if totalSize == 0 then
    throwError "c0_rep_of_record!: '{sName}.sizeof' must be positive"
  for req in [`toBytes, `fromBytes, `toBytes_length, `fromBytes_toBytes, `toBytes_fromBytes] do
    unless env.contains (sName ++ req) do
      throwError "c0_rep_of_record!: missing '{sName ++ req}' (run c0_record_bytes! first)"
  let ctor := getStructureCtor env sName
  let fields := getStructureFields env sName
  let slots ← forallTelescopeReducing ctor.type fun xs _ => do
    if xs.size != fields.size then
      throwError "c0_rep_of_record!: unexpected constructor arity on '{sName}'"
    let mut out : Array AnalyzedSlot := #[]
    for i in [:fields.size] do
      let fnm := fields[i]!.toString
      let fQ := qIdent fnm
      let fty ← whnfR (← inferType xs[i]!)
      if fnm.startsWith "_pad" then
        out := out.push {
          fieldName := fnm, isPad := true, isBitfield := false, isArray := false
          isSubStruct := false, subSize := 0, align := 1, scalarBits? := none
          sroaLeaves? := some [], rebuildSrc? := none
        }
      else if fnm.startsWith "_bf_" then
        let bits := match fty.isAppOfArity ``BitVec 1 with
          | true => (FC.natLit? fty.appArg!).getD 8
          | false => 8
        out := out.push {
          fieldName := fnm, isPad := false, isBitfield := true, isArray := false
          isSubStruct := false, subSize := 0, align := Nat.max 1 (bits / 8)
          scalarBits? := none, sroaLeaves? := none, rebuildSrc? := none
        }
      else if fty.isAppOfArity ``BitVec 1 then
        let some w := FC.natLit? fty.appArg!
          | throwError "c0_rep_of_record!: non-literal BitVec width on '{sName}.{fnm}'"
        if !(w == 8 || w == 16 || w == 32 || w == 64) then
          throwError "c0_rep_of_record!: unsupported BitVec width {w} on '{sName}.{fnm}'"
        let leaf : SroaLeaf := { bits := w, projSrc := fun base => s!"{base}.{fQ}" }
        out := out.push {
          fieldName := fnm, isPad := false, isBitfield := false, isArray := false
          isSubStruct := false, subSize := w / 8, align := w / 8, scalarBits? := some w
          sroaLeaves? := some [leaf]
          rebuildSrc? := some fun idx => (idx + 1, tupProjAt "vs" idx)
        }
      else if fty.isAppOfArity ``LeanQbe.T.FC.C0Arr 2 then
        let rec elemAlignOf (t0 : Lean.Expr) (d : Nat) : MetaM Nat := do
          if d == 0 then return 1
          let t ← whnfR t0
          if t.isAppOfArity ``BitVec 1 then
            return Nat.max 1 (((FC.natLit? t.appArg!).getD 8) / 8)
          if t.isAppOfArity ``LeanQbe.T.FC.C0Arr 2 then
            return ← elemAlignOf (t.getArg! 0) (d - 1)
          if let .const subNm _ := t.getAppFn then
            if isStructure env subNm && (← lookupStructSizeof? subNm).isSome then
              return (← analyzeRecordType subNm (d - 1)).align
          return 1
        let al ← elemAlignOf (fty.getArg! 0) (fuel - 1)
        out := out.push {
          fieldName := fnm, isPad := false, isBitfield := false, isArray := true
          isSubStruct := false, subSize := 0, align := al, scalarBits? := none
          sroaLeaves? := none, rebuildSrc? := none
        }
      else if let .const subNm _ := fty.getAppFn then
        if isStructure env subNm && (← lookupStructSizeof? subNm).isSome then
          let subRec ← analyzeRecordType subNm (fuel - 1)
          let subShortQ := subRec.shortQ
          match subRec.abi with
          | .regHandle subBits _ =>
            let hasToReg := env.contains (subNm ++ `toReg) && env.contains (subNm ++ `fromReg)
            let sroa? := if hasToReg then
                some [{ bits := subBits
                        projSrc := fun base => s!"({subShortQ}.toReg {base}.{fQ})" : SroaLeaf }]
              else none
            let reb? := if hasToReg && !subRec.hasPad then
                some fun idx => (idx + 1, s!"({subShortQ}.fromReg {tupProjAt "vs" idx})")
              else none
            out := out.push {
              fieldName := fnm, isPad := false, isBitfield := false, isArray := false
              isSubStruct := true, subSize := subRec.totalSize, align := subRec.align
              scalarBits? := none, sroaLeaves? := sroa?, rebuildSrc? := reb?
            }
          | .sroa subLeaves subReb? =>
            let lifted := subLeaves.map fun lf =>
              { bits := lf.bits, projSrc := fun base => lf.projSrc s!"{base}.{fQ}" : SroaLeaf }
            let reb? := match subReb? with
              | some _ =>
                if env.contains (subNm ++ `fromRegs) && !subRec.hasPad then
                  none -- keep simple: direct scalar fields rebuild inline; nested SROA via fields
                else none
              | none => none
            out := out.push {
              fieldName := fnm, isPad := false, isBitfield := false, isArray := false
              isSubStruct := true, subSize := subRec.totalSize, align := subRec.align
              scalarBits? := none, sroaLeaves? := some lifted, rebuildSrc? := reb?
            }
          | .memOnly =>
            out := out.push {
              fieldName := fnm, isPad := false, isBitfield := false, isArray := false
              isSubStruct := true, subSize := subRec.totalSize, align := subRec.align
              scalarBits? := none, sroaLeaves? := none, rebuildSrc? := none
            }
        else
          throwError "c0_rep_of_record!: unsupported field type '{fty}' on '{sName}.{fnm}'"
      else
        throwError "c0_rep_of_record!: unsupported field type '{fty}' on '{sName}.{fnm}'"
    return out
  let dataSlots := slots.filter (!·.isPad)
  let hasPad := slots.any (·.isPad)
  let rawAlign := dataSlots.foldl (fun acc s => Nat.max acc s.align) 1
  let align := if totalSize % rawAlign == 0 then rawAlign else Nat.gcd totalSize 8
  let isRegSz := totalSize == 1 || totalSize == 2 || totalSize == 4 || totalSize == 8
  let hasSmallerSub := dataSlots.any fun s => s.isSubStruct && s.subSize < totalSize
  let hasArray := dataSlots.any (·.isArray)
  let abi : InferredAbi :=
    if isRegSz && !hasSmallerSub && !hasArray then
      let single? :=
        if slots.size == 1 && !hasPad && dataSlots.size == 1 then
          match dataSlots[0]!.scalarBits? with
          | some w => if w == 8 * totalSize then some dataSlots[0]!.fieldName else none
          | none => none
        else none
      .regHandle (8 * totalSize) single?
    else if !hasArray && dataSlots.all (·.sroaLeaves?.isSome) then
      let leaves := dataSlots.toList.flatMap fun s => s.sroaLeaves?.getD []
      if 1 ≤ leaves.length && leaves.length ≤ 7 then
        let rebuild? : Option (List (String × String)) :=
          if !hasPad && dataSlots.all (·.rebuildSrc?.isSome) then
            let (_, pairs) := dataSlots.toList.foldl (fun (idx, acc) sl =>
              let (idx', exprStr) := (sl.rebuildSrc?.getD (fun i => (i, ""))) idx
              (idx', acc ++ [(qIdent sl.fieldName, exprStr)])) (0, [])
            some pairs
          else none
        .sroa leaves rebuild?
      else .memOnly
    else .memOnly
  let isPub := !isPrivateName sName
  let rawStr := (privateToUserName sName).toString
  let shortName := (rawStr.splitOn ".").getLast!
  return {
    sName, shortQ := qIdent shortName, isPub, totalSize, align, hasPad, abi
  }

private meta def resolveTargetStructName (id : Ident) : CommandElabM Name := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let raw := id.getId
  let cands := [ns ++ raw, mkPrivateName env (ns ++ raw), raw, mkPrivateName env raw]
  for c in cands do
    if env.contains c && isStructure env c then
      return c
  throwErrorAt id s!"c0_rep_of_record!: unknown structure '{raw}'"

private meta def tyBitsSyntax (w : Nat) : String :=
  match w with
  | 8  => "LeanQbe.T.i8"
  | 16 => "LeanQbe.T.i16"
  | 32 => "LeanQbe.T.i32"
  | 64 => "LeanQbe.T.i64"
  | _  => s!"(LeanQbe.T.Ty.bits {w})"

/-- Emit `BytesRep S`, `Rep S`, codecs, and `@[framecalc]` rules for `recInfo`. -/
private meta def emitRepForRecord (recInfo : AnalyzedRecord)
    (alignOverride? : Option Nat := none) (forceMemOnly : Bool := false) :
    CommandElabM Unit := do
  let sQ := recInfo.shortQ
  let sz := recInfo.totalSize
  let al := alignOverride?.getD recInfo.align
  if al == 0 || sz % al != 0 then
    throwError "c0_rep_of_record!: alignment {al} must be positive and divide sizeof {sz}"
  let q := sz / al
  let isPub := recInfo.isPub
  let expPfx := if isPub then "@[expose] " else ""
  let fcNorm := if isPub then "@[framecalc norm] " else "@[local framecalc norm] "
  let fcBwd := if isPub then "@[framecalc ←] " else "@[local framecalc ←] "
  let fcFwd := if isPub then "@[framecalc →] " else "@[local framecalc →] "
  let simpGrind := if isPub then "@[simp, grind =] " else "@[local simp, local grind =] "
  let effAbi := if forceMemOnly then InferredAbi.memOnly else recInfo.abi
  match effAbi with
  | .regHandle w singleField? =>
    let tyS := tyBitsSyntax w
    let toRegBody := match singleField? with
      | some fld => s!"s.{qIdent fld}"
      | none => s!"BitVec.ofInt {w} (Int.ofBytes ({sQ}.toBytes s))"
    let toBytesToRegPf := match singleField? with
      | some _ => "rfl"
      | none =>
        s!"LeanQbe.T.FC.toBytes_ofInt_ofBytes_eq {sz} ({sQ}.toBytes s) ({sQ}.toBytes_length s)"
    elabRepCmd s!"{expPfx}noncomputable def {sQ}.toReg (s : {sQ}) : BitVec {w} :=\n  {toRegBody}"
    elabRepCmd
      (s!"{expPfx}noncomputable def {sQ}.fromReg (v : BitVec {w}) : {sQ} :=\n" ++
       s!"  {sQ}.fromBytes (Int.toBytes {sz} v.toInt)")
    elabRepCmd
      (s!"theorem {sQ}.toBytes_toReg (s : {sQ}) :\n" ++
       s!"    Int.toBytes {sz} ({sQ}.toReg s).toInt = {sQ}.toBytes s :=\n" ++
       s!"  {toBytesToRegPf}")
    elabRepCmd
      (s!"{simpGrind}theorem {sQ}.fromReg_toReg (s : {sQ}) :\n" ++
       s!"    {sQ}.fromReg ({sQ}.toReg s) = s := by\n" ++
       s!"  dsimp only [{sQ}.fromReg]\n" ++
       s!"  rw [{sQ}.toBytes_toReg, {sQ}.fromBytes_toBytes]")
    let toRegFromRegBody := match singleField? with
      | some _ =>
        s!"  have h := {sQ}.toBytes_fromBytes (Int.toBytes {sz} v.toInt)" ++
        s!" (Int.toBytes_length {sz} v.toInt)\n" ++
        s!"  have h2 := congrArg (fun bs => BitVec.ofInt {w} (Int.ofBytes bs)) h\n" ++
        s!"  rw [{sQ}.toBytes_eq, BitVec.ofInt_ofBytes_toBytes {w} {sz} rfl," ++
        s!" BitVec.ofInt_ofBytes_toBytes {w} {sz} rfl] at h2\n" ++
        s!"  exact h2"
      | none =>
        s!"  dsimp only [{sQ}.toReg, {sQ}.fromReg]\n" ++
        s!"  rw [{sQ}.toBytes_fromBytes (Int.toBytes {sz} v.toInt)" ++
        s!" (Int.toBytes_length {sz} v.toInt)]\n" ++
        s!"  exact BitVec.ofInt_ofBytes_toBytes {w} {sz} rfl v"
    elabRepCmd
      (s!"{simpGrind}theorem {sQ}.toReg_fromReg (v : BitVec {w}) :\n" ++
       s!"    {sQ}.toReg ({sQ}.fromReg v) = v := by\n" ++
       toRegFromRegBody)
    elabRepCmd
      (s!"{expPfx}noncomputable def {sQ}.bytesRep : LeanQbe.T.Rep.BytesRep {sQ} :=\n" ++
       s!"  LeanQbe.T.Rep.BytesRep.mkRegHandle {sz} {al} {tyS} {sQ}.toReg\n" ++
       s!"    {sQ}.toBytes {sQ}.fromBytes (by decide) (by decide) ⟨{q}, rfl⟩\n" ++
       s!"    {sQ}.toBytes_length {sQ}.fromBytes_toBytes true\n" ++
       s!"    (fun _ => {sQ}.toBytes_fromBytes)")
    elabRepCmd
      s!"{expPfx}noncomputable abbrev {sQ}.rep : LeanQbe.T.Rep.Rep {sQ} := {sQ}.bytesRep.toRep"
    elabRepCmd s!"{simpGrind}theorem {sQ}.bytesRep_size : {sQ}.bytesRep.size = {sz} := rfl"
    elabRepCmd
      (s!"{fcNorm}theorem {sQ}.rep_atPtr_eq (p : BitVec 64) (s : {sQ}) :\n" ++
       s!"    {sQ}.rep.atPtr p s = LeanQbe.T.bytes p ({sQ}.toBytes s) := rfl")
    elabRepCmd
      (s!"{fcBwd}theorem {sQ}.argPred_bwd\n" ++
       s!"    (vs : LeanQbe.T.Tup LeanQbe.T.Val [{tyS}]) (m : Mem 64)\n" ++
       s!"    (hm : Std.ExtHashMap.emp m) :\n" ++
       s!"    {sQ}.rep.argPred vs ({sQ}.fromReg vs.1) m :=\n" ++
       s!"  ⟨({sQ}.toReg_fromReg vs.1).symm, hm⟩")
    elabRepCmd
      (s!"{fcBwd}theorem {sQ}.argPred_of_eq\n" ++
       s!"    (vs : LeanQbe.T.Tup LeanQbe.T.Val [{tyS}]) (s : {sQ})\n" ++
       s!"    (heq : LeanQbe.T.FC.Later (vs.1 = {sQ}.toReg s)) (m : Mem 64)\n" ++
       s!"    (hm : Std.ExtHashMap.emp m) :\n" ++
       s!"    {sQ}.rep.argPred vs s m := ⟨heq, hm⟩")
    elabRepCmd
      (s!"{fcFwd}theorem {sQ}.argPred_to_emp\n" ++
       s!"    (vs : LeanQbe.T.Tup LeanQbe.T.Val [{tyS}]) (s : {sQ})\n" ++
       s!"    (m : Mem 64) (hm : {sQ}.rep.argPred vs s m) :\n" ++
       s!"    Std.ExtHashMap.emp m := hm.2")
    elabRepCmd
      (s!"{fcNorm}theorem {sQ}.rep_outSlot_eq\n" ++
       s!"    (outs : LeanQbe.T.Tup LeanQbe.T.Val []) :\n" ++
       s!"    {sQ}.rep.outSlot outs = Std.ExtHashMap.emp := rfl")
  | .sroa leaves rebuild? =>
    let tsElems := String.intercalate ", " (leaves.map fun lf => tyBitsSyntax lf.bits)
    let tsS := s!"[{tsElems}]"
    let tupRhs := leaves.foldr (fun lf acc => s!"({lf.projSrc "s"}, {acc})") "()"
    elabRepCmd
      (s!"{expPfx}noncomputable def {sQ}.toRegs (s : {sQ}) :\n" ++
       s!"    LeanQbe.T.Tup LeanQbe.T.Val {tsS} :=\n" ++
       s!"  {tupRhs}")
    elabRepCmd
      (s!"{expPfx}noncomputable def {sQ}.bytesRep : LeanQbe.T.Rep.BytesRep {sQ} :=\n" ++
       s!"  LeanQbe.T.Rep.BytesRep.mkSroa {sz} {al} {tsS} {sQ}.toRegs\n" ++
       s!"    {sQ}.toBytes {sQ}.fromBytes (by decide) (by decide) ⟨{q}, rfl⟩\n" ++
       s!"    {sQ}.toBytes_length {sQ}.fromBytes_toBytes true\n" ++
       s!"    (fun _ => {sQ}.toBytes_fromBytes)")
    elabRepCmd
      s!"{expPfx}noncomputable abbrev {sQ}.rep : LeanQbe.T.Rep.Rep {sQ} := {sQ}.bytesRep.toRep"
    elabRepCmd s!"{simpGrind}theorem {sQ}.bytesRep_size : {sQ}.bytesRep.size = {sz} := rfl"
    if let some pairs := rebuild? then
      let fldAssigns := String.intercalate ", " (pairs.map fun (f, e) => s!"{f} := {e}")
      elabRepCmd
        (s!"{expPfx}noncomputable def {sQ}.fromRegs\n" ++
         s!"    (vs : LeanQbe.T.Tup LeanQbe.T.Val {tsS}) : {sQ} :=\n" ++
         s!"  \{ {fldAssigns} }")
      elabRepCmd
        (s!"{simpGrind}theorem {sQ}.fromRegs_toRegs (s : {sQ}) :\n" ++
         s!"    {sQ}.fromRegs ({sQ}.toRegs s) = s := by\n" ++
         s!"  cases s; simp [{sQ}.fromRegs, {sQ}.toRegs]")
      let destrLines := String.intercalate "\n" <|
        (List.range leaves.length).map fun _ => "  rcases vs with ⟨_, vs⟩"
      elabRepCmd
        (s!"{simpGrind}theorem {sQ}.toRegs_fromRegs\n" ++
         s!"    (vs : LeanQbe.T.Tup LeanQbe.T.Val {tsS}) :\n" ++
         s!"    {sQ}.toRegs ({sQ}.fromRegs vs) = vs := by\n" ++
         destrLines ++ "\n  cases vs\n  simp [" ++ sQ ++ ".toRegs, " ++ sQ ++ ".fromRegs]")
      elabRepCmd
        (s!"{fcBwd}theorem {sQ}.argPred_bwd\n" ++
         s!"    (vs : LeanQbe.T.Tup LeanQbe.T.Val {tsS}) (m : Mem 64)\n" ++
         s!"    (hm : Std.ExtHashMap.emp m) :\n" ++
         s!"    {sQ}.rep.argPred vs ({sQ}.fromRegs vs) m :=\n" ++
         s!"  ⟨({sQ}.toRegs_fromRegs vs).symm, hm⟩")
    elabRepCmd
      (s!"{fcNorm}theorem {sQ}.rep_atPtr_eq (p : BitVec 64) (s : {sQ}) :\n" ++
       s!"    {sQ}.rep.atPtr p s = LeanQbe.T.bytes p ({sQ}.toBytes s) := rfl")
    elabRepCmd
      (s!"{fcBwd}theorem {sQ}.argPred_of_eq\n" ++
       s!"    (vs : LeanQbe.T.Tup LeanQbe.T.Val {tsS}) (s : {sQ})\n" ++
       s!"    (heq : LeanQbe.T.FC.Later (vs = {sQ}.toRegs s)) (m : Mem 64)\n" ++
       s!"    (hm : Std.ExtHashMap.emp m) :\n" ++
       s!"    {sQ}.rep.argPred vs s m := ⟨heq, hm⟩")
    elabRepCmd
      (s!"{fcFwd}theorem {sQ}.argPred_to_emp\n" ++
       s!"    (vs : LeanQbe.T.Tup LeanQbe.T.Val {tsS}) (s : {sQ})\n" ++
       s!"    (m : Mem 64) (hm : {sQ}.rep.argPred vs s m) :\n" ++
       s!"    Std.ExtHashMap.emp m := hm.2")
    elabRepCmd
      (s!"{fcNorm}theorem {sQ}.rep_outSlot_eq\n" ++
       s!"    (outs : LeanQbe.T.Tup LeanQbe.T.Val []) :\n" ++
       s!"    {sQ}.rep.outSlot outs = Std.ExtHashMap.emp := rfl")
  | .memOnly =>
    elabRepCmd
      (s!"{expPfx}noncomputable def {sQ}.bytesRep : LeanQbe.T.Rep.BytesRep {sQ} :=\n" ++
       s!"  LeanQbe.T.Rep.BytesRep.mkMemOnly {sz} {al}\n" ++
       s!"    {sQ}.toBytes {sQ}.fromBytes (by decide) (by decide) ⟨{q}, rfl⟩\n" ++
       s!"    {sQ}.toBytes_length {sQ}.fromBytes_toBytes true\n" ++
       s!"    (fun _ => {sQ}.toBytes_fromBytes)")
    elabRepCmd
      s!"{expPfx}noncomputable abbrev {sQ}.rep : LeanQbe.T.Rep.Rep {sQ} := {sQ}.bytesRep.toRep"
    elabRepCmd s!"{simpGrind}theorem {sQ}.bytesRep_size : {sQ}.bytesRep.size = {sz} := rfl"
    elabRepCmd
      (s!"{fcNorm}theorem {sQ}.rep_atPtr_eq (p : BitVec 64) (s : {sQ}) :\n" ++
       s!"    {sQ}.rep.atPtr p s = LeanQbe.T.bytes p ({sQ}.toBytes s) := rfl")
    elabRepCmd
      (s!"{fcNorm}theorem {sQ}.rep_argPred_eq\n" ++
       s!"    (vs : LeanQbe.T.Tup LeanQbe.T.Val [LeanQbe.T.i64]) (s : {sQ}) :\n" ++
       s!"    {sQ}.rep.argPred vs s = LeanQbe.T.bytes vs.1 ({sQ}.toBytes s) := rfl")
    elabRepCmd
      (s!"{fcNorm}theorem {sQ}.rep_outSlot_eq\n" ++
       s!"    (outs : LeanQbe.T.Tup LeanQbe.T.Val [LeanQbe.T.i64]) :\n" ++
       s!"    {sQ}.rep.outSlot outs = LeanQbe.T.region outs.1 {sz} := rfl")
    elabRepCmd
      (s!"{simpGrind}theorem {sQ}.rep_outPtrOf_eq\n" ++
       s!"    (outs : LeanQbe.T.Tup LeanQbe.T.Val [LeanQbe.T.i64]) :\n" ++
       s!"    {sQ}.rep.outPtrOf outs = outs.1 := rfl")

private meta def elabOneRepRecord (id : Ident) (alignOverride? : Option Nat := none)
    (forceMemOnly : Bool := false) : CommandElabM Unit := do
  let sName ← resolveTargetStructName id
  let recInfo ← liftTermElabM (analyzeRecordType sName)
  emitRepForRecord recInfo alignOverride? forceMemOnly

/-- `c0_rep_of_record! S` / `c0_rep_of_record! [S1, S2, ...]`: synthesize `S.bytesRep`, `S.rep`,
register codecs, and `@[framecalc]` framing rules for `c0_record_bytes!` structures. -/
syntax "c0_rep_of_record! " ident
  (ppSpace "(" &"align" " := " num ")")?
  (ppSpace "(" &"memOnly" " := " ident ")")? : command
syntax "c0_rep_of_record! " "[" ident,+ "]" : command

elab_rules : command
  | `(c0_rep_of_record! $id:ident $[(align := $al)]? $[(memOnly := $mo)]?) => do
    let forceMem ← match mo with
      | none => pure false
      | some b =>
        match b.getId with
        | `true => pure true
        | `false => pure false
        | _ => throwErrorAt b "expected 'true' or 'false'"
    elabOneRepRecord id (al.map (·.getNat)) forceMem
  | `(c0_rep_of_record! [ $ids:ident,* ]) => do
    for id in ids.getElems do
      elabOneRepRecord id

end LeanQbe.T.Rep
