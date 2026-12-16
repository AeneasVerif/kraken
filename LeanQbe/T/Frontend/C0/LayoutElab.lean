module

public import LeanQbe.T.Frontend.C0.Parser
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Elab
public import LeanQbe.T.Logic.C0StepAttr
public import LeanQbe.T.Logic.FrameCalc
public meta import LeanQbe.T.Frontend.C0.Parser
public meta import LeanQbe.T.Frontend.C0.Layout
public meta import LeanQbe.T.Frontend.C0.Elab
public meta import Lean.Elab.Command

/-!
# `c0_layout_lemmas!` & `c0_decl_and_layout!`: struct footprints and lemmas from C0 layouts

`c0_layout_lemmas! "<C0 source>"` lays out every non-union `struct` of a C0 translation unit
(which may also contain `extern`s and C function definitions) with `Frontend.C0.Layout`
(SysV LP64) and, for each struct `S` with scalar fields (`uN`/`iN`, pointers, including scalars
recursively flattened from embedded non-union structs `structRef` / `anonAggregate false` as
`<outer>_<inner>` at offset `o_outer + o_inner`), generates in the current namespace:

* `structure S` with one `BitVec (8 * sizeof f)` field per scalar C field (flat structs keep
  their exact C names and order; embedded non-union structs flatten to `outer_inner`);
* `S.sizeof : Nat` and `S.At (p : BitVec 64) (s : S) : Mem 64 → Prop`, the separation-logic
  footprint `cell p s.f₀ ⋆ cell (p + o₁) s.f₁ ⋆ …` at the C byte offsets `oᵢ` (padding is
  not owned);
* `@[c0_load] S.load_f : (S.At p s ⋆ R) m → loadVal m (.bits w) (p + o) = some s.f`;
* `@[c0_store] S.store_f v : (S.At p s ⋆ R) m →
    storeOk m (.bits w) (p + o) ∧ (S.At p { s with f := v } ⋆ R) (storeMem m (.bits w) (p + o) v)`.

`c0_decl_and_layout! [pfx] "<C0 source>"` elaborates both `c0_layout_lemmas!` and `c0_decl!`
from a single combined C0 source string so struct definitions are never duplicated.

Field `0` is addressed by `p` itself, matching the lowering of `s->f₀`. The store lemmas update the
state with a record update, so frames over the unchanged fields are free: proofs and invariants
talk about `{ s with f := v }` and never list the other fields. `fstep` / `c0_hstep` find these
lemmas through the `S.At` footprint of the current separation-logic hypotheses. Generated proofs
only use `loadVal_cell` / `store_cell` and `framecalc` (AC frame matching), so they depend on the
standard axioms only.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option backward.match.sparseCases false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

public section

/-- `c0_layout_lemmas! "<C0 source>"`: see the module documentation. -/
syntax (name := c0LayoutLemmasCmd) "c0_layout_lemmas! " str : command

/-- `c0_decl_and_layout! [pfx] "<C0 source>"`: elaborate both `c0_layout_lemmas!` and `c0_decl!`
from a single combined C0 source string without duplicating struct definitions. -/
syntax (name := c0DeclAndLayoutCmd) "c0_decl_and_layout! " (ident)? str : command

end

meta section

open Lean Elab Command

@[noinline] private def failLayoutCmd {α : Type} (msg : String) : CommandElabM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

/-- A scalar struct field: C name, byte offset, and width in bits. -/
public structure LayoutField where
  name : String
  off : Nat
  bits : Nat

/-- Scalar view of a resolved C0 field type (`none` for aggregates, arrays, floats, bitfields). -/
public def scalarBits (env : LayoutEnv) (ty : C0Type) : Option Nat :=
  match resolveType env ty with
  | .ok (.int _ b) => if b == 8 || b == 16 || b == 32 || b == 64 then some b else none
  | .ok (.ptr _) | .ok (.fnPtr _ _) => some 64
  | _ => none

private def layoutFieldsEntries (env : LayoutEnv)
    (goSub : String → Nat → AggregateLayout → List LayoutField)
    (pfx : String) (baseOff : Nat) : List (String × FieldLoc) → List LayoutField
  | [] => []
  | (nm, loc) :: rest =>
    let full := if pfx.isEmpty then nm else pfx ++ "_" ++ nm
    let cur :=
      match loc with
      | .regular off ty _ =>
        let absOff := baseOff + off
        match scalarBits env ty with
        | some b => [⟨full, absOff, b⟩]
        | none =>
          match resolveType env ty with
          | .ok (.structRef tag) =>
            match env.structs.get? tag with
            | some subLay => goSub full absOff subLay
            | none => []
          | .ok (.anonAggregate false fields) =>
            match layoutAggregate env false fields with
            | .ok subLay => goSub full absOff subLay
            | .error _ => []
          | _ => []
      | .bitfield .. => []
    cur ++ layoutFieldsEntries env goSub pfx baseOff rest

private def layoutFieldsGo (env : LayoutEnv) :
    Nat → String → Nat → AggregateLayout → List LayoutField
  | 0, _, _, _ => []
  | fuel + 1, pfx, baseOff, lay =>
    if lay.isUnion then []
    else layoutFieldsEntries env (layoutFieldsGo env fuel) pfx baseOff lay.fields

/-- Scalar fields of an aggregate layout, recursively flattening embedded non-union structs
(`structRef` / `anonAggregate false`) to `<outer>_<inner>` at exact offset `o_outer + o_inner`.
Flat structs keep their exact C field names/offsets; unions, arrays, floats, and bitfields are
skipped (not owned). -/
public def layoutFields (env : LayoutEnv) (lay : AggregateLayout) : List LayoutField :=
  layoutFieldsGo env 64 "" 0 lay

private def hasLayoutKey (k : String) : List (String × AggregateLayout) → Bool
  | [] => false
  | (nm, _) :: rest => nm == k || hasLayoutKey k rest

private def filterOutLayoutKey (k : String) :
    List (String × AggregateLayout) → List (String × AggregateLayout)
  | [] => []
  | e :: rest =>
    if e.1 == k then filterOutLayoutKey k rest else e :: filterOutLayoutKey k rest

private def structLayoutsGo (env : LayoutEnv) :
    List Decl → List (String × AggregateLayout) →
    Except String (List (String × AggregateLayout))
  | [], out => .ok out
  | d :: rest, out =>
    match d with
    | .typedef nm ty =>
      match resolveType env ty with
      | .ok (.anonAggregate false fields) =>
        match layoutAggregate env false fields with
        | .ok lay => structLayoutsGo env rest (out ++ [(nm, lay)])
        | .error err => .error err
      | .ok (.structRef tag) =>
        match env.structs.get? tag with
        | some lay => structLayoutsGo env rest (filterOutLayoutKey tag out ++ [(nm, lay)])
        | none => structLayoutsGo env rest out
      | _ => structLayoutsGo env rest out
    | .structDef sd =>
      if !sd.isUnion && !hasLayoutKey sd.name out then
        match env.structs.get? sd.name with
        | some lay => structLayoutsGo env rest (out ++ [(sd.name, lay)])
        | none => structLayoutsGo env rest out
      else
        structLayoutsGo env rest out
    | _ => structLayoutsGo env rest out

/-- All named, non-union struct layouts of a translation unit (typedef name preferred). -/
public def structLayouts (tu : TranslationUnit) (env : LayoutEnv) :
    Except String (List (String × AggregateLayout)) :=
  structLayoutsGo env tu.decls []

private def q (s : String) : String := "«" ++ s ++ "»"

private def addrOf (f : LayoutField) : String :=
  if f.off == 0 then "p" else "(p + " ++ toString f.off ++ ")"

private def memTy : String := "Std.ExtHashMap (BitVec 64) UInt8"

private def mapFieldLines : List LayoutField → List String
  | [] => []
  | f :: rest => ("  " ++ q f.name ++ " : BitVec " ++ toString f.bits) :: mapFieldLines rest

private def mapCellLines : List LayoutField → List String
  | [] => []
  | f :: rest =>
    ("LeanQbe.T.cell (t := .bits " ++ toString f.bits ++ ") " ++ addrOf f ++ " s." ++ q f.name) ::
      mapCellLines rest

private def mapLoadCmds (sQ hyps : String) : List LayoutField → List String
  | [] => []
  | f :: rest =>
    let bS := toString f.bits
    let cmd :=
      "@[c0_load] theorem " ++ sQ ++ "." ++ q ("load_" ++ f.name) ++ " " ++ hyps ++ "\n" ++
      "    (h : (" ++ sQ ++ ".At p s ⋆ R) m) :\n" ++
      "    LeanQbe.T.loadVal m (.bits " ++ bS ++ ") " ++ addrOf f ++
      " = some s." ++ q f.name ++ " := by\n" ++
      "  unfold " ++ sQ ++
      ".At at h; exact LeanQbe.T.loadVal_cell (by decide) (by framecalc using h)"
    cmd :: mapLoadCmds sQ hyps rest

private def mapStoreCmds (sQ hyps : String) (isSingle : Bool) : List LayoutField → List String
  | [] => []
  | f :: rest =>
    let bS := toString f.bits
    let a := addrOf f
    let fQ := q f.name
    let upd := if isSingle then "{ " ++ fQ ++ " := v }" else "{ s with " ++ fQ ++ " := v }"
    let cmd :=
      "@[c0_store] theorem " ++ sQ ++ "." ++ q ("store_" ++ f.name) ++ " " ++ hyps ++
      " (v : BitVec " ++ bS ++ ")\n" ++
      "    (h : (" ++ sQ ++ ".At p s ⋆ R) m) :\n" ++
      "    LeanQbe.T.storeOk m (.bits " ++ bS ++ ") " ++ a ++ " ∧\n" ++
      "      (" ++ sQ ++ ".At p " ++ upd ++ " ⋆ R)\n" ++
      "        (LeanQbe.T.storeMem m (.bits " ++ bS ++ ") " ++ a ++ " v) := by\n" ++
      "  unfold " ++ sQ ++ ".At at h ⊢\n" ++
      "  obtain ⟨hok, h'⟩ := LeanQbe.T.store_cell (t := .bits " ++ bS ++ ") (a := " ++ a ++
      ") v (by decide)\n    (show (LeanQbe.T.cell " ++ a ++ " s." ++ fQ ++
      " ⋆ _) m by framecalc using h)\n" ++
      "  exact ⟨hok, by dsimp only; framecalc using h'⟩"
    cmd :: mapStoreCmds sQ hyps isSingle rest

/-- Lean source of all declarations generated for struct `S` with fields `fs`. -/
public def layoutCommands (S : String) (size : Nat) (fs : List LayoutField) : List String :=
  let sQ := q S
  let struct := "structure " ++ sQ ++ " where\n" ++ String.intercalate "\n" (mapFieldLines fs)
  let atBody := String.intercalate " ⋆\n    " (mapCellLines fs)
  let sizeDef := "def " ++ sQ ++ ".sizeof : Nat := " ++ toString size
  let atDef := "def " ++ sQ ++ ".At (p : BitVec 64) (s : " ++ sQ ++ ") : " ++ memTy ++
    " → Prop :=\n    " ++ atBody
  let hyps := "{p : BitVec 64} {s : " ++ sQ ++ "} {R : " ++ memTy ++ " → Prop} {m : " ++
    memTy ++ "}"
  let isSingle := match fs with | [_] => true | _ => false
  [struct, sizeDef, atDef] ++ mapLoadCmds sQ hyps fs ++ mapStoreCmds sQ hyps isSingle fs

/-- Parse and elaborate one generated command. -/
public def elabGenerated (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<c0_layout_lemmas!>" with
  | .ok stx => elabCommand stx
  | .error err =>
    failLayoutCmd ("c0_layout_lemmas!: generated code does not parse: " ++ err ++ "\n" ++ src)

private def strInList (x : String) : List String → Bool
  | [] => false
  | y :: ys => x == y || strInList x ys

private def checkFieldNamesUniqueGo (S : String) :
    List LayoutField → List String → CommandElabM Unit
  | [], _ => pure ()
  | f :: rest, seen => do
    if strInList f.name seen then
      failLayoutCmd ("c0_layout_lemmas!: duplicate flattened field '" ++ f.name ++
        "' in struct '" ++ S ++ "'")
    checkFieldNamesUniqueGo S rest (f.name :: seen)

private def elabGeneratedList : List String → CommandElabM Unit
  | [] => pure ()
  | cmd :: rest => do
    elabGenerated cmd
    elabGeneratedList rest

private def elabLayoutsGo (env : LayoutEnv) :
    List (String × AggregateLayout) → Nat → CommandElabM Nat
  | [], emitted => pure emitted
  | (S, lay) :: rest, emitted => do
    let fs := layoutFields env lay
    if fs.isEmpty then
      elabLayoutsGo env rest emitted
    else
      checkFieldNamesUniqueGo S fs []
      elabGeneratedList (layoutCommands S lay.size fs)
      elabLayoutsGo env rest (emitted + 1)

/-- Generate layout structures, footprints, and `c0_load` / `c0_store` lemmas for `src`. -/
public def elabC0Layout (src : String) : CommandElabM Unit := do
  let hdrMap := getC0Headers (← getEnv)
  let tu ← match parseC0 src hdrMap with
    | .ok tu => pure tu
    | .error err => failLayoutCmd err
  let env ← match buildLayoutEnv tu with
    | .ok e => pure e
    | .error err => failLayoutCmd err
  let lays ← match structLayouts tu env with
    | .ok l => pure l
    | .error err => failLayoutCmd err
  if lays.isEmpty then failLayoutCmd "c0_layout_lemmas!: no struct definitions found"
  let emitted ← elabLayoutsGo env lays 0
  if emitted == 0 then
    failLayoutCmd "c0_layout_lemmas!: no struct definitions with scalar fields found"

/-- Elaborate both struct layout lemmas (`elabC0Layout`) and C0 module functions (`elabC0Module`)
from a single combined C0 source string. -/
public def elabC0DeclAndLayout (modPrefix? : Option Name) (src : String)
    (exits : List Sym := []) (forceExpose : Bool := false)
    (registerShapes : Bool := true) (emitModule : Bool := true) : CommandElabM Unit := do
  elabC0Layout src
  elabC0Module modPrefix? src exits forceExpose registerShapes emitModule

@[command_elab c0LayoutLemmasCmd] public def elabC0LayoutCmd : CommandElab := fun stx => do
  unless stx.isOfKind ``c0LayoutLemmasCmd do throw (.internal unsupportedSyntaxExceptionId)
  let src : TSyntax `str := ⟨stx.getArg 1⟩
  elabC0Layout src.getString

@[command_elab c0DeclAndLayoutCmd] public def elabC0DeclAndLayoutCmd : CommandElab := fun stx => do
  unless stx.isOfKind ``c0DeclAndLayoutCmd do throw (.internal unsupportedSyntaxExceptionId)
  let pfxOpt := stx.getArg 1
  let pfx? : Option Name := if pfxOpt.getNumArgs == 1 then some (pfxOpt.getArg 0).getId else none
  let src : TSyntax `str := ⟨stx.getArg 2⟩
  elabC0DeclAndLayout pfx? src.getString

end

end LeanQbe.T.Frontend.C0
