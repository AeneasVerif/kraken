/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rules

/-!
# Shared C0 PHOAS AST Smart Constructors (`Proofs.Lib.C0Ast`)

Compact PHOAS `Expr Val Cont` builders shared across Kissat WP proof modules (`Congruence`,
`Forward`, `Vivify`, `Collect`, `Eliminate`):
1. `Arg`-continuation builders (`qC32`, `qC64`, `qBin32`, `qBin64`, `qZ32`, `qTr64`, `qTr32`,
   `qTr8`, `qSext8`, `qSx8`, `qLd32`, `qLd64`, `qLd8`).
2. `Tup`-continuation builders (`C0Ast.Tup`: `qL`, `qA64`, `qM64`, `qA32`, `qZ32`, `qT32`, `qC64`,
   `qC32`, `qTrunc8`, `qSext8`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.C0Ast

open LeanQbe.T

/-! ## 1. `Arg`-Continuation C0 AST Smart Constructors -/

public abbrev qC32 {rs : List Ty} (o : CmpOp) (a b : Arg Val i32)
    (k : Arg Val .bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp o i32 .bool rfl, args := (a, b, ()) }
    fun r => k (.var r.1)

public abbrev qC64 {rs : List Ty} (o : CmpOp) (a b : Arg Val i64)
    (k : Arg Val .bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp o i64 .bool rfl, args := (a, b, ()) }
    fun r => k (.var r.1)

public abbrev qBin32 {rs : List Ty} (c : OpCode [i32, i32] [i32]) (a b : Arg Val i32)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := c, args := (a, b, ()) } fun r => k (.var r.1)

public abbrev qBin64 {rs : List Ty} (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := c, args := (a, b, ()) } fun r => k (.var r.1)

public abbrev qZ32 {rs : List Ty} (a : Arg Val i32)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (a, ()) } fun r => k (.var r.1)

public abbrev qTr64 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } fun r => k (.var r.1)

public abbrev qTr8 {rs : List Ty} (a : Arg Val i32)
    (k : Arg Val i8 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (a, ()) } fun r => k (.var r.1)

public abbrev qTr32 {rs : List Ty} (a : Arg Val i32)
    (k : Arg Val i8 → Expr Val Cont rs) : Expr Val Cont rs :=
  qTr8 a k

public abbrev qSext8 {rs : List Ty} (a : Arg Val i8)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (a, ()) } fun r => k (.var r.1)

public abbrev qSx8 {rs : List Ty} (a : Arg Val i8)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  qSext8 a k

public abbrev qLd32 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load i32 a fun r => k (.var r)

public abbrev qLd64 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load i64 a fun r => k (.var r)

public abbrev qLd8 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i8 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load i8 a fun r => k (.var r)

/-! ## 2. `Tup`-Continuation C0 AST Smart Constructors (`C0Ast.Tup`) -/

namespace Tup

public abbrev qL {ts rs out : List Ty} (op : OpCode ts rs) (args : LeanQbe.T.Tup (Arg Val) ts)
    (k : LeanQbe.T.Tup Val rs → Expr Val Cont out) : Expr Val Cont out :=
  Expr.let_ { sig := ts, code := op, args := args } k

public abbrev qA64 {out : List Ty} (a b : Arg Val i64)
    (k : LeanQbe.T.Tup Val [i64] → Expr Val Cont out) : Expr Val Cont out :=
  qL (OpCode.add i64) (a, b, ()) k

public abbrev qM64 {out : List Ty} (a b : Arg Val i64)
    (k : LeanQbe.T.Tup Val [i64] → Expr Val Cont out) : Expr Val Cont out :=
  qL (OpCode.mul i64) (a, b, ()) k

public abbrev qA32 {out : List Ty} (a b : Arg Val i32)
    (k : LeanQbe.T.Tup Val [i32] → Expr Val Cont out) : Expr Val Cont out :=
  qL (OpCode.add i32) (a, b, ()) k

public abbrev qZ32 {out : List Ty} (a : Arg Val i32)
    (k : LeanQbe.T.Tup Val [i64] → Expr Val Cont out) : Expr Val Cont out :=
  qL (OpCode.zext 32 64) (a, ()) k

public abbrev qT32 {out : List Ty} (a : Arg Val i64)
    (k : LeanQbe.T.Tup Val [i32] → Expr Val Cont out) : Expr Val Cont out :=
  qL (OpCode.trunc 64 32) (a, ()) k

public abbrev qC64 {out : List Ty} (c : CmpOp) (a b : Arg Val i64)
    (k : LeanQbe.T.Tup Val [Ty.bool] → Expr Val Cont out) : Expr Val Cont out :=
  qL (OpCode.cmp c i64 Ty.bool rfl) (a, b, ()) k

public abbrev qC32 {out : List Ty} (c : CmpOp) (a b : Arg Val i32)
    (k : LeanQbe.T.Tup Val [Ty.bool] → Expr Val Cont out) : Expr Val Cont out :=
  qL (OpCode.cmp c i32 Ty.bool rfl) (a, b, ()) k

public abbrev qTrunc8 {out : List Ty} (a : Arg Val i32)
    (k : LeanQbe.T.Tup Val [i8] → Expr Val Cont out) : Expr Val Cont out :=
  qL (OpCode.trunc 32 8) (a, ()) k

public abbrev qSext8 {out : List Ty} (a : Val i8)
    (k : LeanQbe.T.Tup Val [i32] → Expr Val Cont out) : Expr Val Cont out :=
  qL (OpCode.sext 8 32) (.var a, ()) k

end Tup

end LeanQbe.T.Examples.Kissat.Proofs.Lib.C0Ast
