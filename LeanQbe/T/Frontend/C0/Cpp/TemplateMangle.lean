/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstEval
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# Collision-Free Canonical Template Mangling (`TemplateMangle`)

Pure (non-`meta`) prefix-free, length-prefixed injective mangling for monomorphized
C++0 template specializations (`SOUND-P0-9` / `S3-51`):
* Nominal types are length-prefixed (`N<len><S>`), preventing collisions between
  `Foo<A_B, C>` (`N3A_B`, `N1C`) and `Foo<A, B_C>` (`N1A`, `N3B_C`).
* Const qualification is preserved (`K<enc>`) so `Span<const u8>` (`TKu8`) never
  collides with `Span<u8>` (`Tu8`).
* Negative signed NTTPs encode as `Vi<w>_n<abs>` (valid C99 identifiers with no `-`).
* Maintains `instOrigin : HashMap String InstOriginInfo` mapping every instantiated
  class canonical name back to `(templateCanonPath, canonArgs)` for function template
  argument deduction, plus `emittedOrigins` collision guards.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Canonical, normalized template argument (either a resolved type, a width-normalized NTTP,
or an internal skolemized NTTP used exclusively during partial-ordering subsumption). -/
public inductive CanonTemplateArg : Type
  | typeArg (ty : QualType)
  | valArg (ty : QualType) (val : Int)
  | skolemVal (ty : QualType) (id : Nat)
  deriving BEq, Inhabited, Repr

/-- Provenance of a monomorphized class template specialization (used for argument deduction). -/
public structure InstOriginInfo : Type where
  tmplCanonPath : String
  args : List CanonTemplateArg
  deriving BEq, Inhabited, Repr

/-- Prefix-free injective encoding of a structured C++ path (`["a", "b"]` ≠ `["a__b"]`). -/
private def mangleCanonPath (p : List String) : String :=
  match p with
  | [s] => s!"N{s.length}{s}"
  | _ =>
    let segs := p.map fun seg => s!"{seg.length}_{seg}"
    s!"M{p.length}_{String.intercalate "_" segs}"

/-- Prefix-free injective encoding of a normalized `QualType` for template mangling. -/
public partial def mangleCanonType (qt : QualType) : String :=
  let base : String := match qt.ty with
    | .void => "v"
    | .bool => "b"
    | .int false w => s!"u{w}"
    | .int true w => s!"i{w}"
    | .f64 => "f64"
    | .ptr e => s!"P{mangleCanonType e}"
    | .ref e => s!"R{mangleCanonType e}"
    | .rvalRef e => s!"RR{mangleCanonType e}"
    | .array e (some n) => s!"A{n}_{mangleCanonType e}"
    | .array e none => s!"AU_{mangleCanonType e}"
    | .named p _ | .structTag p _ | .unionTag p _ | .enumTag p _ =>
      mangleCanonPath p
    | .anonAggregate isU flds =>
      let tag := if isU then "Yu" else "Ys"
      let fEnc := flds.map fun f =>
        let nm := f.name.getD ""
        let bw := match f.bitWidth with | some w => s!"w{w}_" | none => ""
        s!"_{nm.length}_{nm}_{bw}{mangleCanonType f.ty}"
      s!"{tag}{flds.length}{String.join fEnc}"
    | .tuple ts => s!"Z{ts.length}{String.join (ts.map mangleCanonType)}"
    | .optional e => s!"O{mangleCanonType e}"
    | .expected ok err => s!"E{mangleCanonType ok}{mangleCanonType err}"
    | .span e => s!"S{mangleCanonType e}"
    | .uniquePtr e => s!"U{mangleCanonType e}"
    | .boringArray e => s!"B{mangleCanonType e}"
    | .inplaceVector e cap => s!"I{cap}_{mangleCanonType e}"
    | .fnPtr ret ps =>
      let stripTop (t : QualType) : QualType :=
        if t.isAnyRef then t else { t with isConst := false }
      let psPart := String.join (ps.map fun p => "_" ++ mangleCanonType (stripTop p))
      s!"F{ps.length}_{mangleCanonType (stripTop ret)}{psPart}"
    | .auto => "Q"
    | .nullptrTy => "X"
    | .templateApp _ _ _ _ | .arrayExpr _ _ | .inplaceVectorExpr _ _ => "W"
  if qt.isConst && !qt.isAnyRef then s!"K{base}" else base

/-- Prefix-free injective encoding of a single `CanonTemplateArg`. -/
public def mangleCanonArg (arg : CanonTemplateArg) : String :=
  match arg with
  | .typeArg ty => s!"T{mangleCanonType ty}"
  | .valArg ty val =>
    match ty.ty with
    | .bool => if val != 0 then "Vb1" else "Vb0"
    | .int false w => s!"Vu{w}_{val.toNat}"
    | .int true w =>
      if val >= 0 then s!"Vi{w}_{val.toNat}"
      else s!"Vi{w}_n{(-val).toNat}"
    | .enumTag p _ | .named p _ =>
      let vs := if val >= 0 then s!"{val.toNat}" else s!"n{(-val).toNat}"
      match p with
      | [s] => s!"Ve{s.length}{s}_{vs}"
      | _ =>
        let segs := p.map fun seg => s!"{seg.length}_{seg}"
        s!"Vm{p.length}_{String.intercalate "_" segs}_{vs}"
    | _ =>
      if val >= 0 then s!"Vi64_{val.toNat}"
      else s!"Vi64_n{(-val).toNat}"
  | .skolemVal _ id => s!"Vsk_{id}"

/-- Compute deterministic, prefix-free mangled specialization name for `stem` + `args`. -/
public def mangleTemplateInst (stem : String) (args : List CanonTemplateArg) : String :=
  if args.isEmpty then s!"{stem}__t0"
  else s!"{stem}__t{args.length}_{String.intercalate "_" (args.map mangleCanonArg)}"

/-- Pretty-print a canonical template argument for diagnostics. -/
public partial def ppCanonQualType (qt : QualType) : String :=
  let base := match qt.ty with
    | .void => "void"
    | .bool => "bool"
    | .int false w => s!"u{w}"
    | .int true w => s!"i{w}"
    | .f64 => "f64"
    | .ptr e => s!"{ppCanonQualType e}*"
    | .ref e => s!"{ppCanonQualType e}&"
    | .rvalRef e => s!"{ppCanonQualType e}&&"
    | .array e (some n) => s!"{ppCanonQualType e}[{n}]"
    | .array e none => s!"{ppCanonQualType e}[]"
    | .named p _ | .structTag p _ | .unionTag p _ | .enumTag p _ => String.intercalate "::" p
    | .optional e => s!"optional<{ppCanonQualType e}>"
    | .expected ok err => s!"expected<{ppCanonQualType ok}, {ppCanonQualType err}>"
    | .span e => s!"span<{ppCanonQualType e}>"
    | .uniquePtr e => s!"UniquePtr<{ppCanonQualType e}>"
    | .boringArray e => s!"Array<{ppCanonQualType e}>"
    | .inplaceVector e cap => s!"InplaceVector<{ppCanonQualType e}, {cap}>"
    | .tuple ts => s!"({String.intercalate ", " (ts.map ppCanonQualType)})"
    | .fnPtr ret ps =>
      s!"{ppCanonQualType ret} (*)({String.intercalate ", " (ps.map ppCanonQualType)})"
    | .anonAggregate isU flds =>
      let kw := if isU then "union" else "struct"
      s!"{kw}\{{flds.length}}"
    | .auto => "auto"
    | .nullptrTy => "nullptr_t"
    | _ => "<template>"
  if qt.isConst && !qt.isAnyRef then s!"const {base}" else base

/-- Pretty-print a `CanonTemplateArg` for error messages and instantiation traces. -/
def ppCanonArg : CanonTemplateArg → String
  | .typeArg ty => ppCanonQualType ty
  | .valArg ty v =>
    match ty.ty with
    | .bool => if v != 0 then "true" else "false"
    | _ => toString v
  | .skolemVal _ id => s!"<skolem_{id}>"

/-- Pretty-print a template instantiation signature `Name<arg1, arg2>`. -/
public def ppInstantiation (tmplName : String) (args : List CanonTemplateArg) : String :=
  s!"{tmplName}<{String.intercalate ", " (args.map ppCanonArg)}>"

/-- Origin and collision-detection registry for monomorphized template symbols. -/
public structure MangleRegistry : Type where
  userNames : Std.HashSet String := {}
  emittedOrigins : Std.HashMap String (String × List CanonTemplateArg) := {}
  instOrigin : Std.HashMap String InstOriginInfo := {}
  deriving Inhabited

/-- Register a user-defined non-template canonical name to guard against template collisions. -/
public def MangleRegistry.recordUserName (reg : MangleRegistry) (canon : String) : MangleRegistry :=
  { reg with userNames := reg.userNames.insert canon }

private def canonArgEqStrict : CanonTemplateArg → CanonTemplateArg → Bool
  | .typeArg t1, .typeArg t2 => constQualEq {} t1 t2
  | .valArg ty1 v1, .valArg ty2 v2 => constQualEq {} ty1 ty2 && v1 == v2
  | .skolemVal ty1 id1, .skolemVal ty2 id2 => constQualEq {} ty1 ty2 && id1 == id2
  | _, _ => false

private def canonArgsEqStrict (as bs : List CanonTemplateArg) : Bool :=
  as.length == bs.length && (as.zip bs).all fun (a, b) => canonArgEqStrict a b

/-- Verify that `mangledCanon` does not collide with a user identifier or a distinct
template instantiation (safe to call before cache/inProgress hits without mutating `reg`). -/
public def MangleRegistry.checkCollision (reg : MangleRegistry) (mangledCanon : String)
    (tmplCanonPath : String) (args : List CanonTemplateArg) : Except String Unit := do
  if reg.userNames.contains mangledCanon then
    let instDesc := ppInstantiation tmplCanonPath args
    throw (s!"C++0 template mangling collision: instantiation '{instDesc}'"
      ++ s!" collides with user-defined identifier '{mangledCanon}'")
  if let some (prevTmpl, prevArgs) := reg.emittedOrigins.get? mangledCanon then
    if prevTmpl != tmplCanonPath || !canonArgsEqStrict prevArgs args then
      throw (s!"C++0 template mangling collision at '{mangledCanon}': " ++
        s!"'{ppInstantiation prevTmpl prevArgs}' vs '{ppInstantiation tmplCanonPath args}'")

/-- Check and record that `mangledCanon` uniquely represents `(tmplCanonPath, args)`.
Fails closed if `mangledCanon` collides with a user-defined identifier or a distinct
template instantiation! -/
public def MangleRegistry.checkAndRecord (reg : MangleRegistry) (mangledCanon : String)
    (tmplCanonPath : String) (args : List CanonTemplateArg) (isClass : Bool) :
    Except String MangleRegistry := do
  reg.checkCollision mangledCanon tmplCanonPath args
  if reg.emittedOrigins.contains mangledCanon then
    return reg
  let reg1 := {
    reg with emittedOrigins := reg.emittedOrigins.insert mangledCanon (tmplCanonPath, args)
  }
  if isClass then
    pure { reg1 with instOrigin := reg1.instOrigin.insert mangledCanon { tmplCanonPath, args } }
  else
    pure reg1

/-- Check whether `ty` is a valid C++0 non-type template parameter type (integral, bool, enum). -/
public def isValidNttpType (env : ConstEvalEnv) (qt : QualType) : Bool :=
  let rqt := resolveConstAlias env qt
  match rqt.ty with
  | .bool | .int _ _ | .enumTag _ _ => true
  | .named p _ => (lookupConstEnumBase? env p).isSome
  | _ => false

end LeanQbe.T.Frontend.C0.Cpp
