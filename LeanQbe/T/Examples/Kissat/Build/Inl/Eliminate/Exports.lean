module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_has_elim_candidates",
  as := [i64],
  rs := [.bool],
  body :=
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 0, .imm (BitVec.ofNat 64 776), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 2, .imm (BitVec.ofNat 64 800), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 4, .imm (BitVec.ofNat 64 64), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.group (sig := [[i64]])
      (TBlocks.cons (ts := [i64])
        (TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 0, .var 5, ())⟩ <|
        TFlat.jnz (.var 0)
          (TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 1, .imm (BitVec.ofNat 64 1), ())⟩ <|
            TFlat.jump (ts := [i64]) 1 (.var 0, ())) <|
            TBlocks.nil) <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 1, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 5, .var 0, ())⟩ <|
          TFlat.load i32 (.var 0) <|
          TFlat.let_ (ts := [i32]) ⟨.and i32, (.var 0, .imm (BitVec.ofNat 32 1), ())⟩ <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .ne i32 .bool rfl,
            (.var 0, .imm (BitVec.ofNat 32 0), ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.sext 32 64, (.imm (BitVec.ofNat 32 1), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.shl i64, (.var 7, .var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 9, .var 0, ())⟩ <|
            TFlat.load i8 (.var 0) <|
            TFlat.let_ (ts := [i8]) ⟨.trunc 32 8, (.imm (BitVec.ofNat 32 0), ())⟩ <|
            TFlat.let_ (ts := [i32]) ⟨.sext 8 32, (.var 1, ())⟩ <|
            TFlat.let_ (ts := [i32]) ⟨.sext 8 32, (.var 1, ())⟩ <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i32 .bool rfl, (.var 1, .var 0, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 14, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 18, .var 0, ())⟩ <|
            TFlat.load i32 (.var 0) <|
            TFlat.let_ (ts := [i32]) ⟨.or i32,
            (.imm (BitVec.ofNat 32 8), .imm (BitVec.ofNat 32 16), ())⟩ <|
            TFlat.let_ (ts := [i32]) ⟨.and i32, (.var 1, .var 0, ())⟩ <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .ne i32 .bool rfl,
            (.var 0, .imm (BitVec.ofNat 32 0), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.ret (.imm true, ())) <|
            TFlat.jump (ts := []) 0 ()) <|
            TFlat.jump (ts := []) 0 ()) <|
          TFlat.jump (ts := []) 0 ()) <|
        TFlat.ret (.imm false, ())) <|
      TBlocks.nil) <|
    TFlat.jump (ts := [i64]) 0 (.imm (BitVec.ofNat 64 0), ()) }

@[expose] def fns : List Fn := [flat0.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Eliminate.Exports
