module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Inl.Bump.Exports

open LeanQbe.T

@[expose] def flat0 : TFlatFn := {
  name := "kissat_rescale_scores",
  as := [i64],
  rs := [],
  body :=
    TFlat.call "kissat_rescale_scores_impl" (as := [i64]) [] (.var 0, ()) <|
    TFlat.ret () }

@[expose] def flat1 : TFlatFn := {
  name := "kissat_move_to_front",
  as := [i64, i32],
  rs := [],
  body :=
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 1, .imm (BitVec.ofNat 64 776), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 2, ())⟩ <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 1, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 4, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 6, .imm (BitVec.ofNat 64 616), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl, (.var 2, .var 0, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.ret ()) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 9, .imm (BitVec.ofNat 64 368), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 11, .imm (BitVec.ofNat 64 376), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 13, .imm (BitVec.ofNat 64 384), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 15, .imm (BitVec.ofNat 64 64), ())⟩ <|
    TFlat.load i64 (.var 0) <|
    TFlat.group (sig := [[]])
      (TBlocks.cons (ts := [])
        (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 16, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 8, .var 0, ())⟩ <|
        TFlat.load i32 (.var 0) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 20, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 10, .var 0, ())⟩ <|
        TFlat.load i32 (.var 0) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 24, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 16, .var 0, ())⟩ <|
        TFlat.store (t := i32) (.imm (BitVec.ofNat 32 4294967295)) (.var 0) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 27, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 17, .var 0, ())⟩ <|
        TFlat.store (t := i32) (.imm (BitVec.ofNat 32 4294967295)) (.var 0) <|
        TFlat.group (sig := [[]])
          (TBlocks.cons (ts := [])
            (TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 31, .imm (BitVec.ofNat 64 616), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i32]) ⟨.trunc 64 32, (.var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 33, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 25, .var 0, ())⟩ <|
            TFlat.store (t := i32) (.var 3) (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 36, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 38, .imm (BitVec.ofNat 64 616), ())⟩ <|
            TFlat.store (t := i64) (.var 1) (.var 0) <|
            TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.ret ()) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 38, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.sext 32 64, (.imm (BitVec.ofNat 32 1), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.shl i64, (.var 1, .var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 25, .var 0, ())⟩ <|
            TFlat.load i8 (.var 0) <|
            TFlat.let_ (ts := [i8]) ⟨.trunc 32 8, (.imm (BitVec.ofNat 32 0), ())⟩ <|
            TFlat.let_ (ts := [i32]) ⟨.sext 8 32, (.var 1, ())⟩ <|
            TFlat.let_ (ts := [i32]) ⟨.sext 8 32, (.var 1, ())⟩ <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i32 .bool rfl, (.var 1, .var 0, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 47, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 49, .imm (BitVec.ofNat 64 624), ())⟩ <|
            TFlat.store (t := i64) (.var 1) (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 49, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 37, .var 0, ())⟩ <|
            TFlat.load i32 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 55, .imm (BitVec.ofNat 64 632), ())⟩ <|
            TFlat.store (t := i64) (.var 1) (.var 0) <|
            TFlat.jump (ts := []) 0 ()) <|
            TFlat.jump (ts := []) 0 ()) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 39, .imm (BitVec.ofNat 64 640), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl,
            (.var 0, .imm (BitVec.ofNat 64 4294967295), ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.jump (ts := []) 1 ()) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 42, .imm (BitVec.ofNat 64 776), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 44, .imm (BitVec.ofNat 64 376), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 46, .imm (BitVec.ofNat 64 384), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 48, .imm (BitVec.ofNat 64 608), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.group (sig := [[i32, i64, i64]])
            (TBlocks.cons (ts := [i32, i64, i64])
            (TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 2, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 54, .imm (BitVec.ofNat 64 640), ())⟩ <|
            TFlat.store (t := i64) (.var 1) (.var 0) <|
            TFlat.group (sig := [[]])
            (TBlocks.cons (ts := [])
            (TFlat.jump (ts := []) 3 ()) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 55, .imm (BitVec.ofNat 64 624), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 0, .var 13, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 58, .imm (BitVec.ofNat 64 624), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 13, .var 0, ())⟩ <|
            TFlat.load i32 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 64, .imm (BitVec.ofNat 64 632), ())⟩ <|
            TFlat.store (t := i64) (.var 1) (.var 0) <|
            TFlat.jump (ts := []) 0 ()) <|
            TFlat.jump (ts := []) 0 ()) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 1, .var 9, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 1, .var 10, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i32]) ⟨.add i32, (.var 4, .imm (BitVec.ofNat 32 1), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 4, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 9, .var 0, ())⟩ <|
            TFlat.store (t := i32) (.var 2) (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 6, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 13, .var 0, ())⟩ <|
            TFlat.load i32 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 9, .imm (BitVec.ofNat 64 1), ())⟩ <|
            TFlat.jump (ts := [i32, i64, i64]) 1 (.var 7, .var 1, .var 0, ())) <|
            TFlat.jump (ts := []) 0 ()) <|
            TFlat.jump (ts := []) 0 ()) <|
            TBlocks.nil) <|
            TFlat.jump (ts := [i32, i64, i64]) 0
            (.imm (BitVec.ofNat 32 0), .var 0, .imm (BitVec.ofNat 64 0), ())) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 42, .imm (BitVec.ofNat 64 640), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 0, .imm (BitVec.ofNat 64 1), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 45, .imm (BitVec.ofNat 64 640), ())⟩ <|
            TFlat.store (t := i64) (.var 1) (.var 0) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 45, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 33, .var 0, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 49, .imm (BitVec.ofNat 64 640), ())⟩ <|
            TFlat.load i64 (.var 0) <|
            TFlat.let_ (ts := [i32]) ⟨.trunc 64 32, (.var 0, ())⟩ <|
            TFlat.store (t := i32) (.var 0) (.var 3) <|
            TFlat.jump (ts := []) 0 ()) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 5, ())⟩ <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 37, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 40, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 42, .imm (BitVec.ofNat 64 608), ())⟩ <|
            TFlat.store (t := i64) (.var 1) (.var 0) <|
            TFlat.jump (ts := []) 0 ()) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 7, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 30, .var 0, ())⟩ <|
            TFlat.store (t := i32) (.var 43) (.var 0) <|
            TFlat.jump (ts := []) 0 ()) <|
            TBlocks.nil) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 6, ())⟩ <|
            TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 29, ())⟩ <|
            TFlat.jnz (.var 0)
            (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 12, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 34, .imm (BitVec.ofNat 64 616), ())⟩ <|
            TFlat.store (t := i64) (.var 1) (.var 0) <|
            TFlat.jump (ts := []) 0 ()) <|
            TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 8, ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
            TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 24, .var 0, ())⟩ <|
            TFlat.store (t := i32) (.var 15) (.var 0) <|
            TFlat.jump (ts := []) 0 ()) <|
          TBlocks.nil) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 10, ())⟩ <|
        TFlat.let_ (ts := [.bool]) ⟨.cmp .uge i64 .bool rfl, (.var 0, .var 29, ())⟩ <|
        TFlat.jnz (.var 0)
          (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 8, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 34, .imm (BitVec.ofNat 64 608), ())⟩ <|
          TFlat.store (t := i64) (.var 1) (.var 0) <|
          TFlat.jump (ts := []) 0 ()) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 12, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 22, .var 0, ())⟩ <|
        TFlat.store (t := i32) (.var 11) (.var 0) <|
        TFlat.jump (ts := []) 0 ()) <|
      TBlocks.nil) <|
    TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 16, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.sext 32 64, (.imm (BitVec.ofNat 32 1), ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.shl i64, (.var 1, .var 0, ())⟩ <|
    TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 3, .var 0, ())⟩ <|
    TFlat.load i8 (.var 0) <|
    TFlat.let_ (ts := [i8]) ⟨.trunc 32 8, (.imm (BitVec.ofNat 32 0), ())⟩ <|
    TFlat.let_ (ts := [i32]) ⟨.sext 8 32, (.var 1, ())⟩ <|
    TFlat.let_ (ts := [i32]) ⟨.sext 8 32, (.var 1, ())⟩ <|
    TFlat.let_ (ts := [.bool]) ⟨.cmp .ne i32 .bool rfl, (.var 1, .var 0, ())⟩ <|
    TFlat.jnz (.var 0)
      (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 25, ())⟩ <|
      TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 27, .imm (BitVec.ofNat 64 624), ())⟩ <|
      TFlat.load i64 (.var 0) <|
      TFlat.let_ (ts := [.bool]) ⟨.cmp .eq i64 .bool rfl, (.var 2, .var 0, ())⟩ <|
      TFlat.jnz (.var 0)
        (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 29, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 21, .var 0, ())⟩ <|
        TFlat.load i32 (.var 0) <|
        TFlat.group (sig := [[]])
          (TBlocks.cons (ts := [])
            (TFlat.jump (ts := []) 1 ()) <|
          TBlocks.nil) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
        TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 0, .var 32, ())⟩ <|
        TFlat.jnz (.var 0)
          (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 2, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 37, .imm (BitVec.ofNat 64 624), ())⟩ <|
          TFlat.store (t := i64) (.var 1) (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 4, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 25, .var 0, ())⟩ <|
          TFlat.load i32 (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 43, .imm (BitVec.ofNat 64 632), ())⟩ <|
          TFlat.store (t := i64) (.var 1) (.var 0) <|
          TFlat.jump (ts := []) 0 ()) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 35, ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
        TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 25, .var 0, ())⟩ <|
        TFlat.load i32 (.var 0) <|
        TFlat.group (sig := [[]])
          (TBlocks.cons (ts := [])
            (TFlat.jump (ts := []) 1 ()) <|
          TBlocks.nil) <|
        TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
        TFlat.let_ (ts := [.bool]) ⟨.cmp .ult i64 .bool rfl, (.var 0, .var 38, ())⟩ <|
        TFlat.jnz (.var 0)
          (TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 2, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 43, .imm (BitVec.ofNat 64 624), ())⟩ <|
          TFlat.store (t := i64) (.var 1) (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 4, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 4), ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 31, .var 0, ())⟩ <|
          TFlat.load i32 (.var 0) <|
          TFlat.let_ (ts := [i64]) ⟨.zext 32 64, (.var 0, ())⟩ <|
          TFlat.let_ (ts := [i64]) ⟨.add i64, (.var 49, .imm (BitVec.ofNat 64 632), ())⟩ <|
          TFlat.store (t := i64) (.var 1) (.var 0) <|
          TFlat.jump (ts := []) 0 ()) <|
        TFlat.jump (ts := []) 0 ()) <|
      TFlat.jump (ts := []) 0 ()) <|
    TFlat.jump (ts := []) 0 () }

@[expose] def fns : List Fn := [flat0.toFn, flat1.toFn]

end LeanQbe.T.Examples.Kissat.Build.Inl.Bump.Exports
