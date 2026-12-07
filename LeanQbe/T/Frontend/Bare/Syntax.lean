/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# BARE (`draft-devault-bare-15`) Surface AST (`Frontend.Bare.Syntax`)

Pure `Init`-only surface abstract syntax tree matching Section 3.2 ABNF of IETF
`draft-devault-bare-15` verbatim:
* `Pos` and `ParseError` for 1-based line/column parser diagnostics.
* `EnumValDecl`, `UnionArmDecl`, `StructFieldDecl`, `RawTy`, `RawTypeDecl`, and `RawSchema`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Frontend.Bare

/-- Source position (0-based UTF-8 byte offset, 1-based line and column). -/
structure Pos where
  offset : Nat := 0
  line   : Nat := 1
  col    : Nat := 1
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Structured parse failure with exact byte/line/column location. -/
structure ParseError where
  pos : Pos
  msg : String
  deriving DecidableEq, Repr, BEq, Inhabited

instance : ToString ParseError where
  toString e := s!"line {e.pos.line}, col {e.pos.col} (byte {e.pos.offset}): {e.msg}"

/-- Raw enum variant declaration (`enum-value = enum-value-name [[WS] "=" [WS] integer]`). -/
structure EnumValDecl where
  name : String
  val? : Option Nat := none
  deriving DecidableEq, Repr, BEq, Inhabited

mutual
  /-- Unresolved surface BARE type matching `any-type` in `draft-devault-bare-15` §3.2 ABNF. -/
  inductive RawTy : Type where
    | uint
    | int
    | u8
    | u16
    | u32
    | u64
    | i8
    | i16
    | i32
    | i64
    | f32
    | f64
    | bool
    | str
    | data (len? : Option Nat := none)
    | void
    | enum (values : List EnumValDecl)
    | optional (inner : RawTy)
    | list (elem : RawTy) (len? : Option Nat := none)
    | map (key : RawTy) (val : RawTy)
    | union (members : List UnionArmDecl)
    | struct (fields : List StructFieldDecl)
    | userRef (name : String)
    deriving Repr, BEq, Inhabited

  /-- Raw union arm declaration (`union-member = any-type [[WS] "=" [WS] integer]`). -/
  structure UnionArmDecl : Type where
    ty   : RawTy
    tag? : Option Nat := none
    deriving Repr, BEq, Inhabited

  /-- Raw struct field declaration (`struct-field = 1*ALPHA [WS] ":" [WS] any-type`). -/
  structure StructFieldDecl : Type where
    name : String
    ty   : RawTy
    deriving Repr, BEq, Inhabited
end

/-- Top-level user type declaration (`user-type = "type" WS user-type-name WS any-type`). -/
structure RawTypeDecl where
  name : String
  ty   : RawTy
  deriving Repr, BEq, Inhabited

/-- Complete parsed BARE schema (`schema = [WS] user-types [WS]`). -/
structure RawSchema where
  decls : List RawTypeDecl
  deriving Repr, BEq, Inhabited

end LeanQbe.T.Frontend.Bare

end
