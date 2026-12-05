module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Gates.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_find_if_then_else_gate_fallback",
  as := [i64, i32, i32, i32],
  rs := [.bool],
  body :=
    TFlat.call "kissat_find_ite_gate_side_fallback" (as := [i64, i32, i32, i32, .bool]) [.bool]
      (.var 3, .var 2, .var 1, .var 0, .imm false, ()) <|
    TFlat.jnz (.var 0)
      (TFlat.ret (.imm true, ())) <|
    TFlat.call "kissat_find_ite_gate_side_fallback" (as := [i64, i32, i32, i32, .bool]) [.bool]
      (.var 4, .var 3, .var 2, .var 1, .imm true, ()) <|
    TFlat.ret (.var 0, ()) }

@[expose] def flat1 : TFlatFn := {
  name := "kissat_elim_heap_up",
  as := [i64, i64, i32],
  rs := [],
  body :=
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 2, .imm (BitVec.ofNat 64 776), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 4, .imm (BitVec.ofNat 64 768), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 4, ())⟩ <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 3, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ugt i64 .bool rfl, (.var 7, .var 4, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 9, .imm (BitVec.ofNat 64 848), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 11, .imm (BitVec.ofNat 64 824), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 11, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 8, .var 0, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 5, .var 0, ())⟩ <|
    TFlat.load i32 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 18, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 18, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 9, .var 0, ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.group (sig := [[i64]])
      (TBlocks.cons (ts := [i64])
        (TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 15, .var 0, ())⟩ <|
        TFlat.store (t := i32) (.var 25) (.var 0) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 25, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 22, .var 0, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 19, .var 0, ())⟩ <|
        TFlat.let_ (ts := [i32]) ⟨.trunc 64 32, (.var 6, ())⟩ <|
        TFlat.store (t := i32) (.var 0) (.var 1) <|
        TFlat.ret ()) <|
      TBlocks.nil) <|
    TFlat.group (sig := [[i64]])
      (TBlocks.cons (ts := [i64])
        (TFlat.let_ (ts := [.bool]) ⟨.cmp .ugt i64 .bool rfl,
          (.var 0, .imm (BitVec.ofNat 64 0), ())⟩ <|
        TFlat.jnz (.var 0)
          (TFlat.let_ (ts := [i64]) ⟨.sub i64, (.var 1, .imm (BitVec.ofNat 64 1), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.sext 32 64, (.imm (BitVec.ofNat 32 1), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.lshr i64, (.var 1, .var 0, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 19, .var 0, ())⟩ <|
          TFlat.load i32 (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 29, ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i64]) 1 (.var 9, ())) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 2, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 23, .var 0, ())⟩ <|
          TFlat.load i64 (.var 0) <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 14, ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i64]) 1 (.var 14, ())) <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 14, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 29, .var 0, ())⟩ <|
          TFlat.store (t := i32) (.var 9) (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 9, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 36, .var 0, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 33, .var 0, ())⟩ <|
          TFlat.let_ (ts := [i32]) ⟨.trunc 64 32, (.var 20, ())⟩ <|
          TFlat.store (t := i32) (.var 0) (.var 1) <|
          TFlat.jump (ts := [i64]) 0 (.var 17, ())) <|
        TFlat.jump (ts := [i64]) 1 (.var 1, ())) <|
      TBlocks.nil) <|
    TFlat.jump (ts := [i64]) 0 (.var 5, ()) }

@[expose] def flat2 : TFlatFn := {
  name := "kissat_elim_heap_down",
  as := [i64, i64, i32],
  rs := [],
  body :=
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 2, .imm (BitVec.ofNat 64 776), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 4, .imm (BitVec.ofNat 64 768), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 4, ())⟩ <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 3, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ugt i64 .bool rfl, (.var 7, .var 4, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 9, .imm (BitVec.ofNat 64 848), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 11, .imm (BitVec.ofNat 64 824), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 11, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 8, .var 0, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 5, .var 0, ())⟩ <|
    TFlat.load i32 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 18, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 18, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 9, .var 0, ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.group (sig := [[i64]])
      (TBlocks.cons (ts := [i64])
        (TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 15, .var 0, ())⟩ <|
        TFlat.store (t := i32) (.var 25) (.var 0) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 25, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 22, .var 0, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 19, .var 0, ())⟩ <|
        TFlat.let_ (ts := [i32]) ⟨.trunc 64 32, (.var 6, ())⟩ <|
        TFlat.store (t := i32) (.var 0) (.var 1) <|
        TFlat.ret ()) <|
      TBlocks.nil) <|
    TFlat.group (sig := [[i64]])
      (TBlocks.cons (ts := [i64])
        (TFlat.jnz (.imm true)
          (TFlat.let_ (ts := [i64]) ⟨.sext 32 64, (.imm (BitVec.ofNat 32 1), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.shl i64, (.var 1, .var 0, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 0, .imm (BitVec.ofNat 64 1), ())⟩ <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 27, ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i64]) 1 (.var 4, ())) <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 1, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 19, .var 0, ())⟩ <|
          TFlat.load i32 (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 29, ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i64]) 1 (.var 9, ())) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 2, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 23, .var 0, ())⟩ <|
          TFlat.load i64 (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 10, .imm (BitVec.ofNat 64 1), ())⟩ <|
          TFlat.group (sig := [[i32, i64, i64]])
            (TBlocks.cons (ts := [i32, i64, i64])
            (TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 18, .var 0, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.jump (ts := [i64]) 2 (.var 18, ())) <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 18, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 33, .var 0, ())⟩ <|
            TFlat.store (t := i32) (.var 5) (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 5, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 40, .var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 37, .var 0, ())⟩ <|
            TFlat.let_ (ts := [i32]) ⟨.trunc 64 32, (.var 24, ())⟩ <|
            TFlat.store (t := i32) (.var 0) (.var 1) <|
            TFlat.jump (ts := [i64]) 1 (.var 9, ())) <|
            TBlocks.nil) <|
          TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 0, .var 38, ())⟩ <|
          TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 1, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 30, .var 0, ())⟩ <|
            TFlat.load i32 (.var 0) <|
            TFlat.group (sig := [[i32, i64, i64]])
            (TBlocks.cons (ts := [i32, i64, i64])
            (TFlat.jump (ts := [i32, i64, i64]) 1 (.var 2, .var 1, .var 0, ())) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 0, .var 40, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 2, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 34, .var 0, ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .ugt i64 .bool rfl, (.var 0, .var 11, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 7, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 8), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 39, .var 0, ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.jump (ts := [i32, i64, i64]) 0 (.var 11, .var 15, .var 0, ())) <|
            TFlat.jump (ts := [i32, i64, i64]) 0 (.var 18, .var 22, .var 12, ())) <|
            TFlat.jump (ts := [i32, i64, i64]) 0 (.var 13, .var 17, .var 7, ())) <|
          TFlat.jump (ts := [i32, i64, i64]) 0 (.var 8, .var 12, .var 2, ())) <|
        TFlat.jump (ts := [i64]) 1 (.var 0, ())) <|
      TBlocks.nil) <|
    TFlat.jump (ts := [i64]) 0 (.var 5, ()) }

@[expose] def fns : List Fn := [flat0.toFn, flat1.toFn, flat2.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Gates.Exports
