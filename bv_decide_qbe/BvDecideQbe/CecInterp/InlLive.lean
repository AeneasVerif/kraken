/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Examples.Kissat.Src.Reduce
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Src.Search
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Internal
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Search
public import LeanQbe.T.Examples.Kissat.Build.Inl.Float64.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Arena.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Limits.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Tiers.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Collect.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Clause.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Extend.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Watch.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Dense.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Gates.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Reorder.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Restart.Exports
public import LeanQbe.T.Examples.Kissat.Build.Inl.Parse.Exports
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Examples.Kissat.Src.Internal
meta import LeanQbe.T.Examples.Kissat.Src.Reduce
meta import LeanQbe.T.Examples.Kissat.Src.Eliminate
meta import LeanQbe.T.Examples.Kissat.Src.Search
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Internal
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Search
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Float64.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Arena.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Limits.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Tiers.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Collect.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Clause.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Extend.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Watch.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Dense.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Gates.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Reorder.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Restart.Exports
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Parse.Exports

/-!
# Live Plan-Inlined Subsystems (`Internal`, `Reduce`, `Eliminate`, `Search`) for `CecInterp`

Consolidates the 4 live `inline_seg!` segments (`Internal`, `Reduce`, `Eliminate`, `Search`)
consumed by `BvDecideQbe.CecInterp.InlFull`.
-/

set_option autoImplicit false

public section

open LeanQbe.T
open scoped LeanQbe.T

namespace BvDecideQbe.CecInterp.InlLive

namespace Internal

@[expose] def flat0 : TFlatFn := {
  name := "kissat_classify",
  as := [i64],
  rs := [],
  body :=
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 0, .imm (BitVec.ofNat 64 504), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 2, .imm (BitVec.ofNat 64 488), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 2, .var 0, ())⟩ <|
    TFlat.group (sig := [[.bool]])
      (TBlocks.cons (ts := [.bool])
        (TFlat.group (sig := [[i64]])
          (TBlocks.cons (ts := [i64])
            (TFlat.group (sig := [[i64]])
            (TBlocks.cons (ts := [i64])
            (TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.ret ()) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [i64]) ⟨.sub i64, (.var 8, .imm (BitVec.ofNat 64 2304), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.sext 32 64, (.imm (BitVec.ofNat 32 0), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 2, .var 0, ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .ne i64 .bool rfl,
            (.var 0, .imm (BitVec.ofNat 64 5563713847938078769), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := []) 0 ()) <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64,
            (.imm (BitVec.ofNat 64 25), .imm (BitVec.ofNat 64 8), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 6, .var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64,
            (.imm (BitVec.ofNat 64 25), .imm (BitVec.ofNat 64 8), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 8, .var 0, ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.and i64,
            (.var 0, .imm (BitVec.ofNat 64 4294967295), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.and i64,
            (.var 12, .imm (BitVec.ofNat 64 4294967295), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.sext 32 64, (.imm (BitVec.ofNat 32 32), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.shl i64, (.var 1, .var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.or i64, (.var 3, .var 0, ())⟩ <|
            TFlat.store (t := i64) (.var 0) (.var 8) <|
            TFlat.jump (ts := []) 0 ()) <|
            TBlocks.nil) <|
            TFlat.jnz (.var 1)
            (TFlat.let_ (ts := [i64]) ⟨.or i64, (.var 0, .imm (BitVec.ofNat 64 2), ())⟩ <|
            TFlat.jump (ts := [i64]) 0 (.var 0, ())) <|
            TFlat.let_ (ts := [i64]) ⟨.not i64, (.imm (BitVec.ofNat 64 2), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.and i64, (.var 1, .var 0, ())⟩ <|
            TFlat.jump (ts := [i64]) 0 (.var 0, ())) <|
          TBlocks.nil) <|
        TFlat.let_ (ts := [i64]) ⟨.sub i64, (.var 6, .imm (BitVec.ofNat 64 2304), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.sext 32 64, (.imm (BitVec.ofNat 32 0), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 2, .var 0, ())⟩ <|
        TFlat.load i64 (.var 0) <|
        TFlat.let_ (ts := [.bool]) ⟨.cmp .ne i64 .bool rfl,
          (.var 0, .imm (BitVec.ofNat 64 5563713847938078769), ())⟩ <|
        TFlat.jnz (.var 0)
          (TFlat.jump (ts := [i64]) 0 (.imm (BitVec.ofNat 64 0), ())) <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64,
          (.imm (BitVec.ofNat 64 25), .imm (BitVec.ofNat 64 8), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 6, .var 0, ())⟩ <|
        TFlat.load i64 (.var 0) <|
        TFlat.let_ (ts := [i64]) ⟨.sext 32 64, (.imm (BitVec.ofNat 32 32), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.lshr i64, (.var 1, .var 0, ())⟩ <|
        TFlat.jump (ts := [i64]) 0 (.var 0, ())) <|
      TBlocks.nil) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ugt i64 .bool rfl,
      (.var 0, .imm (BitVec.ofNat 64 100000), ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 6, .imm (BitVec.ofNat 64 504), ())⟩ <|
      TFlat.load i64 (.var 0) <|
      TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 1000), ())⟩ <|
      TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 4, .imm (BitVec.ofNat 64 990), ())⟩ <|
      TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 1, .var 0, ())⟩ <|
      TFlat.jnz (.var 0)
        (TFlat.jump (ts := [.bool]) 0 (.imm true, ())) <|
      TFlat.jump (ts := [.bool]) 0 (.imm false, ())) <|
    TFlat.jump (ts := [.bool]) 0 (.imm false, ()) }

@[expose] def exportsFns : List Fn := [flat0.toFn]

inline_seg! inl LeanQbe.T.Examples.Kissat.Src.Internal.fns
  (plan := LeanQbe.T.Examples.Kissat.Build.Oracle.Internal.plan)
  (deps := LeanQbe.T.Examples.Kissat.Build.Inl.Float64.Exports.fns)
  (exports := exportsFns)

end Internal

namespace Reduce

inline_seg! inl LeanQbe.T.Examples.Kissat.Src.Reduce.fns
  (plan := LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce.plan)
  (deps :=
    LeanQbe.T.Examples.Kissat.Build.Inl.Collect.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Tiers.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Float64.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Limits.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Arena.Exports.fns
    ++ Internal.exportsFns)

end Reduce

namespace Eliminate

inline_seg! inl LeanQbe.T.Examples.Kissat.Src.Eliminate.fns
  (plan := LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate.plan)
  (deps :=
    LeanQbe.T.Examples.Kissat.Build.Inl.Gates.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Limits.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Dense.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Watch.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Extend.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Clause.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Arena.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Collect.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Float64.Exports.fns
    ++ Internal.exportsFns)
  (exports := LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.Exports.fns)

end Eliminate

namespace Search

inline_seg! inl LeanQbe.T.Examples.Kissat.Src.Search.fns
  (plan := LeanQbe.T.Examples.Kissat.Build.Oracle.Search.plan)
  (deps :=
    LeanQbe.T.Examples.Kissat.Build.Inl.Collect.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Reorder.Exports.fns
    ++ Internal.exportsFns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Restart.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Parse.Exports.fns
    ++ LeanQbe.T.Examples.Kissat.Build.Inl.Extend.Exports.fns)

end Search

end BvDecideQbe.CecInterp.InlLive
