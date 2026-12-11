/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Examples.Kissat.Src.Internal
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Internal
public import LeanQbe.T.Examples.Kissat.Build.Inl.Float64.Exports
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Examples.Kissat.Src.Internal
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Internal
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Float64.Exports

/-! # Live Plan-Inlined Subsystem `Internal` for `BvDecideQbe.CecInterp` -/

set_option autoImplicit false

public section

namespace BvDecideQbe.CecInterp.InlInternal

open LeanQbe.T
open scoped LeanQbe.T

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

end BvDecideQbe.CecInterp.InlInternal
