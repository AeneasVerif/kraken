module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Heap.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_bubble_up",
  as := [i64, i32],
  rs := [],
  body :=
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 1, .imm (BitVec.ofNat 64 776), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 2, ())⟩ <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 1, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 5, .imm (BitVec.ofNat 64 200), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 7, .imm (BitVec.ofNat 64 208), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 9, .imm (BitVec.ofNat 64 216), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 10, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 4, .var 0, ())⟩ <|
    TFlat.load i32 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 16, .imm (BitVec.ofNat 64 248), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 2, .var 0, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 19, .imm (BitVec.ofNat 64 248), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ugt i64 .bool rfl, (.var 0, .var 18, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 7, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 17, .var 0, ())⟩ <|
    TFlat.load i32 (.var 0) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ne i32 .bool rfl, (.var 0, .var 25, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 26, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 18, .var 0, ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.group (sig := [[i32]])
      (TBlocks.cons (ts := [i32])
        (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 27, .var 0, ())⟩ <|
        TFlat.store (t := i32) (.var 34) (.var 0) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 34, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 28, .var 0, ())⟩ <|
        TFlat.store (t := i32) (.var 6) (.var 0) <|
        TFlat.ret ()) <|
      TBlocks.nil) <|
    TFlat.group (sig := [[i32]])
      (TBlocks.cons (ts := [i32])
        (TFlat.let_ (ts := [.bool]) ⟨.cmp .ugt i32 .bool rfl,
          (.var 0, .imm (BitVec.ofNat 32 0), ())⟩ <|
        TFlat.jnz (.var 0)
          (TFlat.let_ (ts := [i32]) ⟨.sub i32, (.var 1, .imm (BitVec.ofNat 32 1), ())⟩ <|
          TFlat.let_ (ts := [i32]) ⟨.lshr i32, (.var 0, .imm (BitVec.ofNat 32 1), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 30, .var 0, ())⟩ <|
          TFlat.load i32 (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 37, ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i32]) 1 (.var 9, ())) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 2, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 32, .var 0, ())⟩ <|
          TFlat.load i64 (.var 0) <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 14, ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i32]) 1 (.var 14, ())) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 14, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 41, .var 0, ())⟩ <|
          TFlat.store (t := i32) (.var 10) (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 10, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 42, .var 0, ())⟩ <|
          TFlat.store (t := i32) (.var 20) (.var 0) <|
          TFlat.jump (ts := [i32]) 0 (.var 17, ())) <|
        TFlat.jump (ts := [i32]) 1 (.var 1, ())) <|
      TBlocks.nil) <|
    TFlat.jump (ts := [i32]) 0 (.var 16, ()) }

@[expose] def fns : List Fn := [flat0.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Heap.Exports
